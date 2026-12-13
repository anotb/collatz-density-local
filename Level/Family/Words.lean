module

public import Level.Five.Main

/-!
# Visits above an arbitrary entrance threshold

Only the mass at the end of the initial comparison and the height of
the seed affect selection of the terminal words. The path from that
seed to a prescribed target can be supplied afterwards.
-/

@[expose] public section

namespace CollatzLocal.Gate

open Finset CollatzPosDens.Level.FixedTime Five Five.LateSchedule Five.LateMoment

variable {N t : ℕ}

/-- The binary length at the reset is known exactly. -/
theorem first_level (h : 523385440 ≤ clockLevel N t) :
    ∃ j, 0.2243 * lateLength j ≤ clockLevel N t ∧
      clockLevel N t ≤ 0.2517 * lateLength j := by
  have hinit : 0.2243 * (lateLength 0 : ℝ) ≤ clockLevel N t := by
    have he : lateLength 0 = 2333417028 := Entry.endpoint.1
    rw [he]
    exact le_trans (by norm_num) h
  refine clock_level_select (by norm_num) hinit (fun i => (late_bounds i).2.1) ?_
  intro i
  linarith only [(late_bounds i).2.2, Nat.cast_nonneg (α := ℝ) (lateLength i)]

/-- A common lower bound on N/t suffices for the first comparison. -/
theorem level_of_ratio (ht : 0 < t) (hN : 2 ^ (523385442 : ℕ) * t ≤ N) :
    523385440 ≤ clockLevel N t := by
  have ha : (2 : ℝ) ^ (523385442 : ℕ) * t ≤ N := by exact_mod_cast hN
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hb : (2 : ℝ) ^ (523385440 : ℕ) ≤ (N : ℝ) / (9/4) / t := by
    rw [le_div_iff₀ ht', le_div_iff₀ (by norm_num : (0:ℝ) < 9/4)]
    refine le_trans ?_ ha
    rw [show (523385442 : ℕ) = 523385440 + 2 by rfl, pow_add, mul_right_comm _ _ (9/4:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) ht'.le
  have hr := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hb
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hr
  unfold clockLevel
  exact_mod_cast hr

end CollatzLocal.Gate
end
