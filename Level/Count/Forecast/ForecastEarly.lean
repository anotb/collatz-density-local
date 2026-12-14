module

public import Level.Count.Forecast.Forecast

/-!
# Restarting the comparison after 144 scalar steps

Only the first 144 unmarked estimates are needed when the remaining
stages use bounded marks. To reuse the finite induction, continue the
forecast by a constant and copy the delayed mass into the unused slots.
-/

@[expose] public section
namespace CollatzLocal.Narrow

structure ForecastEarly (M B : ℕ → ℝ) : Prop where
  delay : ∀ j < 254, B (j + 3) ≤ M j
  step : ∀ j < 144, |M (j + 1) - M j| ≤ forecastE j * Real.sqrt (B j) + forecastF j

structure ClockStart (M : ℕ → ℝ) (T : ℝ) : Prop where
  floor : 0.046 ≤ T
  anchor : M 144 ≤ T
  parents : ∀ j, 141 ≤ j → j < 144 → M j ≤ 1.2 * T

namespace ForecastEarly

variable {M B : ℕ → ℝ}

private def cut (M : ℕ → ℝ) (j : ℕ) : ℝ := M (min j 144)
private def parents (M B : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < 144 then B j else cut M (j - 3)

private theorem delay_cut (h : ForecastEarly M B) (j : ℕ) (hj : j < 254) :
    parents M B (j + 3) ≤ cut M j := by
  unfold parents
  split
  · unfold cut
    rw [min_eq_left (by omega : j ≤ 144)]
    exact h.delay j hj
  · rw [Nat.add_sub_cancel]

private theorem step_cut (h : ForecastEarly M B) (j : ℕ) :
    |cut M (j + 1) - cut M j| ≤
      forecastE j * Real.sqrt (parents M B j) + forecastF j := by
  rcases lt_or_ge j 144 with hj | hj
  · unfold cut parents
    rw [min_eq_left (by omega : j + 1 ≤ 144), min_eq_left hj.le, if_pos hj]
    exact h.step j hj
  · unfold cut
    rw [min_eq_right (by omega : 144 ≤ j + 1), min_eq_right hj, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (forecastE_nonneg j) (Real.sqrt_nonneg _)) (forecastF_nonneg j)

/-- The upper calculation needs neither the fine score nor positive
lower bounds on the weights of the initial family. -/
theorem cap (h : ForecastEarly M B) (h₀ : M 0 ≤ 52) (hb : ∀ j < 3, B j ≤ 100) :
    ClockStart M 78 := by
  have hc : ForecastCap (cut M) (parents M B) := by
    refine ⟨h₀, fun j hj => ?_, h.delay_cut, fun j _ => ?_⟩
    · rw [parents, if_pos (by omega : j < 144)]
      exact hb j hj
    · exact (le_abs_self _).trans (h.step_cut j)
  have hm := (forecast_cap hc).1
  refine ⟨by norm_num, hm 144 (by decide), fun j hl hu => ?_⟩
  have hj := hm j (by omega)
  rw [cut, min_eq_left hu.le] at hj
  exact hj.trans (by norm_num)

theorem start (h : ForecastEarly M B) (h₀ : 5.02 ≤ M 0 - forecastPenalty B)
    (hb : ∀ i < 3, 0 ≤ B i) : ClockStart M (M 144) := by
  have hc : ForecastControl (cut M) (parents M B) := by
    refine ⟨?_, fun j hj => ?_, h.delay_cut, fun j _ => ?_⟩
    · simpa [cut, forecastPenalty, parents] using h₀
    · rw [parents, if_pos (by omega : j < 144)]
      exact hb j hj
    · have he := h.step_cut j
      rw [abs_sub_comm] at he
      exact (le_abs_self _).trans he
  have hm : 0.046 ≤ M 144 := hc.lower 144 (by decide)
  have hr := (forecast_finite hc).late_ratio
  have h₁ : 0.99925 * M 141 ≤ M 142 := hr 141 (by decide) (by decide)
  have h₂ : 0.99925 * M 142 ≤ M 143 := hr 142 (by decide) (by decide)
  have h₃ : 0.99925 * M 143 ≤ M 144 := hr 143 (by decide) (by decide)
  refine ⟨hm, le_rfl, fun j hl hu => ?_⟩
  interval_cases j <;> linarith only [hm, h₁, h₂, h₃]

end ForecastEarly
end CollatzLocal.Narrow
end
