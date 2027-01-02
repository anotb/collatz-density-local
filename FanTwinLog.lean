module
public import FanTwinDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A uniform lower estimate for the log of a probability multiplier. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

private theorem negative_log (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 544 / 1000) :
    -x - 82/100 * x^2 ≤ Real.log (1 - x) := by
  let r := x + (82:ℝ)/100*x^2
  have hl : 0 < 1-x := by linarith
  rw [← Real.exp_le_exp, Real.exp_log hl,show -x-82/100*x^2 = -r by unfold r; ring,
    Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hs : 0 ≤ r := by dsimp [r]; positivity
  have h := Real.sum_le_exp_of_nonneg hs 5
  suffices 1 ≤ (1-x) * (∑ i ∈ range 5, r^i / (Nat.factorial i : ℝ)) by
    linarith only [this,mul_le_mul_of_nonneg_left h hl.le]
  norm_num [sum_range_succ,Nat.factorial]
  have H (n : ℕ) : x^(n+2) ≤ (544/1000)^n * x^2 := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hu n) (sq_nonneg _)
  unfold r
  linarith only [sq_nonneg x,H 1,H 2,H 3,H 4,H 5,H 6,H 7]


private theorem positive_log (x : ℝ) (hx : 0 ≤ x) :
    x - 82/100 * x^2 ≤ Real.log (1 + x) := by
  let y := Real.sqrt (1+x)
  have hy : 0 < y := by unfold y; positivity
  have he : y^2 = 1+x := Real.sq_sqrt (by positivity)
  have hg : 0 ≤ y-1 := by nlinarith
  have hm := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv,show Real.log y = Real.log (1+x)/2 from Real.log_sqrt (by positivity)] at hm
  have hl := mul_le_mul_of_nonneg_left hm hy.le
  rw [mul_sub,mul_inv_cancel₀ hy.ne'] at hl
  have ht : 0 ≤ (y-1)^3 * (3*y^2+9*y+8) := by positivity
  apply le_of_mul_le_mul_left _ hy
  linarith only [hl,ht,show 0 ≤ y*x^2 by positivity,
    congrArg (fun v : ℝ => (3*y*(v-1+x)-4*y)*(v-(1+x))) he]

theorem log_lower {x : ℝ} (hx : |x| ≤ 544/1000) :
    x - 82/100 * x^2 ≤ Real.log (1 + x) := by
  rcases le_total 0 x with h|h
  · exact positive_log x h
  simpa [sub_eq_add_neg] using negative_log (-x) (by linarith) (by linarith only [(abs_le.mp hx).1])

end Twin

end Tide
#print axioms Tide.Twin.log_lower
end CollatzLocal.TritCube.Path.Fan
end
end
