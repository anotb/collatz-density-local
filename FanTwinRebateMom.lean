module
public import FanTwinRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! First and second moments paid by the two signed edge estimates. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Look
open scoped Classical
set_option maxHeartbeats 1850000

private theorem split_edge (x : ℕ) (v : Bool) :
    mix2 (move x v) (diag x v false) (diag x v true) +
    mix2 (move x v) (diagonal x v false) (diagonal x v true) = edgeB x v := by
  simp only [mix2,diag,diagonal]
  linarith only [congrArg (fun c : ℝ => c * edgeB x v) (maskFair.total (move x v))]

theorem diag_mean (j x : ℕ) :
    pair diag false j x = moment 1 j x - pair diagonal false j x := by
  rw [eq_sub_iff_add_eq]
  induction j generalizing x with
  | zero =>
    rw [pair_zero,pair_zero,local2_eq,local2_eq]
    change _ = reward 1 x
    rw [reward,pow_one,pow_one,← split_edge x false,← split_edge x true]
    unfold mix2
    ring
  | succ j ih =>
    rw [pair_step,pair_step,Pack.moment_succ,← ih,← ih (move x true)]
    simp only [mix2,Bool.false_eq_true,↓reduceIte]
    ring

theorem quad_mean {j x : ℕ} (hb : Rows j x) (a b : ℝ) :
    a^2 * pair dsq false j x + b^2 * pair rsq false j x +
      2*a*b * pair cross true j x ≤ 342/10000*(a^2+b^2) := by
  have hd : pair dsq false j x + |pair cross true j x| ≤ 342/10000 := hb.quad false
  have hr : pair rsq false j x + |pair cross true j x| ≤ 342/10000 := hb.quad true
  have hm : |2*a*b| ≤ a^2 + b^2 := by
    exact abs_le.mpr ⟨by linarith only [sq_nonneg (a+b)],by linarith only [sq_nonneg (a-b)]⟩
  have h := mul_le_mul_of_nonneg_right hm (abs_nonneg (pair cross true j x))
  rw [← abs_mul] at h
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg a),
    mul_le_mul_of_nonneg_left hr (sq_nonneg b), (le_abs_self _).trans h]

#print axioms diag_mean
#print axioms quad_mean

end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
