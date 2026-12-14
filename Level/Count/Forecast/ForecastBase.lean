module

public import Level.FixedTime.Transfer

/-!
# The three delayed comparisons at the fine entrance

The three older forecasts need different upper bounds.  Separate estimates
for their ratios to the third forecast let us use the uncentred square-root
estimate throughout, including after the initial time windows.
-/

@[expose] public section
namespace CollatzLocal.Narrow

noncomputable def forecastPenalty (B : ℕ → ℝ) : ℝ :=
  0.19 * (0.217702461085 * B 0 + 0.196355326703 * B 1 + 0.190096599398 * B 2)

/-- Removing two endpoint windows from the fine score costs at most .745. -/
theorem forecast_entrance {F M : ℝ} {P B : ℕ → ℝ}
    (hs : 5.765 ≤ F - forecastPenalty P) (hl : F ≤ M + 0.745)
    (hp : ∀ i < 3, B i ≤ P i) :
    5.02 ≤ M - forecastPenalty B := by
  unfold forecastPenalty at *
  linarith only [hs, hl, hp 0 (by decide), hp 1 (by decide), hp 2 (by decide)]

private theorem young_forecast {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt b ≤ a * b + 1 / (4 * a) := by
  have hp : 0 < 4 * a := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  nlinarith only [sq_nonneg (2 * a * Real.sqrt b - 1),
    congrArg (fun x : ℝ => 4 * a ^ 2 * x) (Real.sq_sqrt hb)]

structure ForecastStart (M : ℕ → ℝ) : Prop where
  floor : 3.7877 ≤ M 3
  first : 0.55 * M 0 ≤ M 3
  second : 0.63 * M 1 ≤ M 3
  third : 0.73 * M 2 ≤ M 3

/-- At an initial index i, use slope .19 before i and .19(1-z) from i
onwards. This proves the lower ratio z from index i to index 3. -/
theorem forecast_start {M B : ℕ → ℝ}
    (hs : 5.02 ≤ M 0 - forecastPenalty B) (hb : ∀ j < 3, 0 ≤ B j)
    (h₀ : M 0 - M 1 ≤ 0.217702461085 * Real.sqrt (B 0) + 0.148207)
    (h₁ : M 1 - M 2 ≤ 0.196355326703 * Real.sqrt (B 1) + 0.152845)
    (h₂ : M 2 - M 3 ≤ 0.190096599398 * Real.sqrt (B 2) + 0.136242) :
    ForecastStart M := by
  unfold forecastPenalty at hs
  have h (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : j < 3) :=
    young_forecast ha (hb j hj)
  have h0 := h 0.19 (by norm_num) 0 (by decide)
  have h1 := h 0.19 (by norm_num) 1 (by decide)
  have h2 := h 0.19 (by norm_num) 2 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hs, h₀, h₁, h₂, h0, h1, h2]
  · linarith only [hs, h₀, h₁, h₂,
      h 0.0855 (by norm_num) 0 (by decide), h 0.0855 (by norm_num) 1 (by decide),
      h 0.0855 (by norm_num) 2 (by decide)]
  · linarith only [hs, h₀, h₁, h₂, h0,
      h 0.0703 (by norm_num) 1 (by decide), h 0.0703 (by norm_num) 2 (by decide)]
  · linarith only [hs, h₀, h₁, h₂, h0, h1, h 0.0513 (by norm_num) 2 (by decide)]

end CollatzLocal.Narrow
end
