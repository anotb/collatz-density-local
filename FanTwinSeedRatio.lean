module
public import FanTwinSeedBase
import all FanTideMomentSeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Interpret one rational cell at a time. Values on forbidden branches
are ignored, but their denominators stay positive in the integer mixing rule. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Seed
open _root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack (den den_pos alternate mix)
local notation "sh" => _root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack.side
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def val (z : ℕ × ℕ) : ℝ := (z.1:ℝ)/z.2
abbrev Cells := Bool → Bool → ℕ → ℕ × ℕ

def branch (T : Cells) (x : ℕ) (v : Bool) : ℕ × ℕ :=
  let y := move x v
  mix y (T v false y) (T v true y)

def table (T : Cells) (x : ℕ) : ℕ × ℕ :=
  mix x (branch T x false) (branch T x true)

theorem pos (x : ℕ) : 0 < (den x:ℝ) := by exact_mod_cast den_pos x

private theorem den_cast (x : ℕ) (hx : x%3 ≠ 0) : (den x:ℝ) = maskW x := by
  have hp : 1 ≤ maskWN x := (by decide : 1 ≤ 321940281).trans (maskWN_lower x hx)
  rw [den,max_eq_right hp]
  rfl

theorem signed (x : ℕ) (hx : x%3 ≠ 0) (s : Bool) :
    (sh s x:ℝ) / den x = (1+sign s * Read.chi x)/2 := by
  have hu : maskHN x ≤ maskWN x := by have := maskHN_upper x; omega
  have hp := maskW_pos x hx
  rw [den_cast _ hx]
  cases s <;> simp only [_root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack.side,
    sign,Bool.false_eq_true,↓reduceIte,Nat.cast_sub hu,Read.chi]
  · change maskH x / maskW x = _
    field_simp
    ring
  · change (maskW x-maskH x) / maskW x = _
    field_simp
    ring

theorem edge (x : ℕ) (v s : Bool) (hy : move x v % 3 ≠ 0) :
    (sh (s != v) (move x v) : ℝ) / den (move x v) = (1+sign s*edgeB x v)/2 := by
  rw [signed _ hy,edgeB,Read.B]
  cases s <;> cases v <;> norm_num [sign,Look.sg]

theorem back (y : ℕ) (u s : Bool) (hz : move y u % 3 ≠ 0) :
    let z := move y u
    (sh s (alternate z u):ℝ) / den (alternate z u) =
      (1+sign s*Read.chi (Read.undo z (!u)))/2 := by
  have h : alternate (move y u) u % 243 = Read.undo (move y u) (!u) % 243 := by
    cases u <;> norm_num [alternate,Read.undo,bit,move] <;> omega
  have hu := undoUnit _ (!u) hz
  dsimp only
  rw [signed _ (by omega : alternate (move y u) u % 3 ≠ 0),Read.chi_congr h]

theorem direct (y : ℕ) (u : Bool) (hz : move y u %3 ≠ 0) :
    (sh (!u) (move y u):ℝ) / den (move y u) = maskP y u ∧
    (sh u (move y u):ℝ) / den (move y u) = 1-maskP y u := by
  rw [signed _ hz,signed _ hz,Read.maskP_coin y u hz]
  cases u <;> norm_num [sign,Read.coin,Look.probBit,Look.sg] <;> ring

private theorem mix_val {x : ℕ} {a b : ℕ × ℕ} (hx : x%3 ≠ 0)
    (ha : 0 < a.2) (hb : 0 < b.2) :
    val (mix x a b) = mix2 x (val a) (val b) := by
  have hu := maskW_pos x hx
  have ha' : 0 < (a.2:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b.2:ℝ) := by exact_mod_cast hb
  simp only [val,mix,mix2,maskLaw_false x hx,maskLaw_true x hx,
    Nat.cast_mul,Nat.cast_add,den_cast x hx]
  field_simp

private theorem table_val (T : Cells) (f : Probe) (x : ℕ) (hx : x%3 ≠ 0)
    (hp : ∀ v u y, 0 < (T v u y).2)
    (ht : ∀ v u, legal x v → legal (move x v) u →
      val (T v u (move x v)) = f x v u) :
    val (table T x) = local2 f x := by
  have posB (v : Bool) : 0 < (branch T x v).2 := by
    exact Nat.mul_pos (Nat.mul_pos (den_pos _) (hp _ _ _)) (hp _ _ _)
  rw [table,mix_val hx (posB false) (posB true),local2_eq]
  refine mix2_valid (f:=fun v => val (branch T x v))
    (g:=fun v => mix2 (move x v) (f x v false) (f x v true)) ?_
  intro v hv
  unfold branch
  dsimp only
  rw [mix_val (next_unit hx hv) (hp _ _ _) (hp _ _ _)]
  exact mix2_valid (f:=fun u => val (T v u (move x v))) (g:=f x v)
    (fun u hu => ht v u hv hu)

theorem compare (T : Cells) (f g : Probe) (a b : ℝ) (flip : Bool) (x : ℕ) (hx : x%3 ≠ 0)
    (hp : ∀ v u y, 0 < (T v u y).2)
    (ht : ∀ v u, legal x v → legal (move x v) u →
      val (T v u (move x v)) = (1 + a*f x v u + b*sign flip*g x v u)/2) :
    directed f g a b 0 flip x ≤
      (((1073741824*(table T x).1+(table T x).2-1)/(table T x).2:ℕ):ℝ) := by
  have hm := table_val T (fun y v u => (1+a*f y v u+b*sign flip*g y v u)/2) x hx hp ht
  have he :
      val (table T x) = (1+a*local2 f x+b*sign flip*local2 g x)/2 := by
    rw [hm]
    unfold local2
    simp only [div_eq_inv_mul,expected_mul,expected_add,expected_const maskFair]
  apply le_trans _ (Tide.Pack.roundHi _ _)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  change directed f g a b 0 flip x ≤ 1073741824 * val (table T x)
  rw [directed,pair_zero,pair_zero,he]
  exact le_of_eq (by ring)

#print axioms signed
#print axioms compare
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Seed
end
end
