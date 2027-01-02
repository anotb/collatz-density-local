module
public import FanSeedRiseDef
public import D37Profile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The one-step coefficients and the pressure exponent. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile.SeedRise
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 500000

theorem price : Rate rule (463/500) (761/50000) := by
  refine ⟨by norm_num,by decide,?_,?_,?_,?_⟩
  · have h := rpow_lower 463 500 1 4 74358792 R (by decide) (by decide) (by decide) (by decide +kernel)
    rw [Nat.cast_one] at h
    exact h
  · exact rpow_lower 463 500 3 2 390751257 R (by decide) (by decide) (by decide) (by decide +kernel)
  · exact rpow_lower 463 500 3 4 205658473 R (by decide) (by decide) (by decide) (by decide +kernel)
  · change ((2:ℝ)^(761/50000:ℝ) * R/R)^16 * (rule.peak:ℝ) ≤ 3*R
    rw [mul_div_cancel_right₀ _ Rpos.ne']
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : (3125:ℕ) ≠ 0)).mp
    rw [mul_pow,← pow_mul, ← Real.rpow_mul_natCast (by norm_num),
      show (761/50000:ℝ) * ((16 * 3125:ℕ):ℝ) = ((761:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact_mod_cast lower_peak

#print axioms price
end CollatzLocal.Narrow.DensityRoute.Port.Profile.SeedRise
end
