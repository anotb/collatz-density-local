module

public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scale for the normal quantile table

Sum the first 78 terms of the expansion of −log(1−x) at x = 1/2.
The remaining tail is bounded by 2^(-78).
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss
open Real

-- Evaluate the rational partial sum and its remainder at once.
set_option maxHeartbeats 1600000 in
theorem log_scale :
    ((69314718055994530941713 : ℕ) : ℝ) ≤ 10 ^ 23 * log 2 ∧
    10 ^ 23 * log 2 ≤ ((69314718055994530941742 : ℕ) : ℝ) := by
  have t : |(2⁻¹ : ℝ)| = 2⁻¹ := abs_of_pos (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(2⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 78
  rw [t] at h
  norm_num1 at h
  rw [one_div (2 : ℝ), log_inv] at h
  obtain ⟨hl,hr⟩ := abs_le.mp h
  push_cast
  constructor <;> linarith only [hl, hr]

end CollatzLocal.Narrow.Gauss
end
