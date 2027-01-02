module
public import FanTwinMoments
public import FanTwinPackDef
public import FanTwinQuadDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two inverse steps use at most seven input trits. The finite
tables retain both branches, including those of probability zero. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

theorem mix2_valid {y : ℕ} {f g : Bool → ℝ}
    (h : ∀ e, legal y e → f e = g e) :
    mix2 y (f false) (f true) = mix2 y (g false) (g true) := by
  have m (e : Bool) : maskLaw y e * f e = maskLaw y e * g e := by
    rcases (maskFair.nn y e).eq_or_lt with h0|hp
    · rw [←h0,zero_mul,zero_mul]
    rw [h e (maskFair.action y e hp)]
  exact congrArg₂ (· + ·) (m false) (m true)

def observe (F : ℝ → ℝ → ℝ → ℝ) : Probe :=
  fun x v u => F (diagonal x v u) (diag x v u) (side x v u)

private theorem first_mod (x : ℕ) (hx : x%3 ≠ 0) (v : Bool) :
    move (x%2187) v % 729 = move x v % 729 := by
  cases v with
  | false => norm_num [move]; omega
  | true =>
    simp only [move,↓reduceIte]
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (2*x-1)]
    have hm : (2*(x%2187)-1)%2187 = (2*x-1)%2187 := by omega
    exact congrArg (· / 3) hm

private theorem edge_mod (x : ℕ) (hx : x%3 ≠ 0) (v : Bool) (hv : legal x v)
    (u : Bool) (F : ℝ → ℝ → ℝ → ℝ) :
    observe F (x%2187) v u = observe F x v u := by
  have h1 := first_mod x hx v
  have hy := next_unit hx hv
  have hy' : move (x%2187) v % 3 ≠ 0 := by omega
  have h2 : move (move (x%2187) v) u % 243 = move (move x v) u % 243 := by
    rw [←mask_move_mod729 _ _ hy',h1,mask_move_mod729 _ _ hy]
  have hp : p (x%2187) v u = p x v u := by
    rw [p,p,← maskP_mod729 _ _ hy',h1,maskP_mod729 _ _ hy]
  have he : edgeB (x%2187) v = edgeB x v := by
    rw [edgeB,edgeB,Read.B,Read.B,Read.chi_congr (by omega :
      move (x%2187) v % 243 = move x v % 243)]
  have hc : Read.chi (Read.undo (move (move (x%2187) v) u) (!u)) =
      Read.chi (Read.undo (move (move x v) u) (!u)) := by
    apply Read.chi_congr
    cases u <;> norm_num [Read.undo,bit] <;> omega
  rw [observe,observe,diagonal,diagonal,diag,diag,side,side,hp,he,hc]

/-- Any common real test on the three basic probes needs seven trits. -/
theorem local2_mod2187 (F : ℝ → ℝ → ℝ → ℝ) (x : ℕ) (hx : x%3 ≠ 0) :
    local2 (observe F) (x%2187) = local2 (observe F) x := by
  let m (y : ℕ) (v : Bool) := mix2 (move y v)
    (observe F y v false) (observe F y v true)
  have hm (v : Bool) (hv : legal x v) : m (x%2187) v = m x v := by
    have hw (u : Bool) : maskLaw (move (x%2187) v) u = maskLaw (move x v) u := by
      rw [← maskLaw_mod_of_dvd (by decide : 243 ∣ 729) (move (x%2187) v),
        first_mod x hx,maskLaw_mod_of_dvd (by decide : 243 ∣ 729)]
    simp only [m,mix2,hw,edge_mod x hx v hv]
  rw [local2_eq,local2_eq]
  change mix2 (x%2187) (m (x%2187) false) (m (x%2187) true) = mix2 x (m x false) (m x true)
  have h := mix2_valid (y:=x) (f:=m (x%2187)) (g:=m x) hm
  simpa only [mix2,maskLaw_mod_of_dvd (by decide : 243 ∣ 2187)] using h

theorem directed_mod2187 (F G : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (flip : Bool)
    (x : ℕ) (hx : x%3 ≠ 0) :
    directed (observe F) (observe G) a b 0 flip (x%2187) =
      directed (observe F) (observe G) a b 0 flip x := by
  rw [directed,directed,pair_zero,pair_zero,pair_zero,pair_zero,
    local2_mod2187 F x hx,local2_mod2187 G x hx]

#print axioms local2_mod2187
#print axioms directed_mod2187
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
