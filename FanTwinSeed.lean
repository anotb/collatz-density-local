module
public import FanTwinSeedLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Each quadratic cell pairs both signs of one probe with the two
corresponding signs of the other probe over the same denominator. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open _root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack (den den_pos alternate)
local notation "sh" => _root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack.side
local notation "qa" => Quad.atom
local notation "qs" => Quad.scale
local notation "qc" => Quad.cell
set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

private theorem scale_pos (u : Bool) (y : ℕ) : 0 < qs u y :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (den_pos _)) (den_pos _)) (den_pos _)

private theorem atom_eval (sg pos v u : Bool) (x : ℕ)
    (hy : move x v % 3 ≠ 0) (hz : move (move x v) u %3 ≠ 0) :
    (qa sg pos v u (move x v):ℝ) / qs u (move x v) =
      (1+sign pos * (if sg then side x v u else diag x v u))/2 := by
  let y := move x v
  let z := move y u
  let w := alternate z u
  have he :
      (qa sg pos v u y:ℝ) / qs u y =
        ((sh (!u) z:ℝ) / den z)/2 + ((sh u z:ℝ) / den z) *
        (if sg then (sh pos w:ℝ)/den w else (sh (pos != v) y:ℝ)/den y) := by
    change (((sh (!u) z * den y * den w +
      2 * sh u z * (if sg then sh pos w * den y else sh (pos != v) y * den w) : ℕ):ℝ) /
      ((2 * den z * den y * den w : ℕ):ℝ)) = _
    have hy' := Seed.pos y
    have hz' := Seed.pos z
    have hw' := Seed.pos w
    cases sg <;> simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
      Bool.false_eq_true,↓reduceIte] <;> field_simp
  dsimp only [w,z,y] at he
  have hp := Seed.direct _ _ hz
  have hb := Seed.back _ _ pos hz
  dsimp only at hb
  rw [he,hp.1,hp.2,hb,Seed.edge x v pos hy,diag,side,p]
  split <;> ring

private theorem quad_eval (sg flip v u : Bool) (x : ℕ)
    (hy : move x v % 3 ≠ 0) (hz : move (move x v) u %3 ≠ 0) :
    Seed.val (qc sg flip v u (move x v)) =
      (1 + 1/2 * (if sg then rsq else dsq) x v u + 1/2 * sign flip * cross x v u)/2 := by
  let y := move x v
  let h := qs u y
  let i := qa sg true v u y
  let j := qa sg false v u y
  let k := qa (!sg) flip v u y
  let l := qa (!sg) (!flip) v u y
  have he : Seed.val (qc sg flip v u y) =
      (((i:ℝ)/h)^2 + ((j:ℝ)/h)^2 + (i:ℝ)/h*((k:ℝ)/h) + (j:ℝ)/h*((l:ℝ)/h))/2 := by
    change (((i*i+j*j+i*k+j*l : ℕ):ℝ)/((2*h*h : ℕ):ℝ)) = _
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
    ring
  dsimp only [h,i,j,k,l,y] at he
  rw [he,atom_eval _ _ _ _ _ hy hz,atom_eval _ _ _ _ _ hy hz,
    atom_eval _ _ _ _ _ hy hz,atom_eval _ _ _ _ _ hy hz]
  cases sg <;> cases flip <;> simp only [sign,cross,rsq,dsq,Bool.false_eq_true,
    Bool.not_true,Bool.not_false,↓reduceIte] <;> ring

theorem quad_seed (sg flip : Bool) (x : ℕ) (hx : x%3 ≠ 0) :
    directed (if sg then rsq else dsq) cross (1/2) (1/2) 0 flip x ≤
      (Quad.seed sg flip (x%2187):ℝ) := by
  have hs : directed (if sg then rsq else dsq) cross (1/2) (1/2) 0 flip (x%2187) =
      directed (if sg then rsq else dsq) cross (1/2) (1/2) 0 flip x := by
    cases sg
    · exact directed_mod2187 (fun _ d _ => d^2) (fun _ d s => d*s) _ _ _ _ hx
    · exact directed_mod2187 (fun _ _ s => s^2) (fun _ d s => d*s) _ _ _ _ hx
  have hy : x%2187%3 ≠ 0 := by omega
  rw [← hs]
  refine Seed.compare (qc sg flip) (if sg then rsq else dsq) cross (1/2) (1/2) flip _ hy ?_ ?_
  · intro v u y
    exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (scale_pos u y)) (scale_pos u y)
  · intro v u hv hu
    exact quad_eval sg flip v u _ (next_unit hy hv) (next_unit (next_unit hy hv) hu)

#print axioms linear_seed
#print axioms quad_seed
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
