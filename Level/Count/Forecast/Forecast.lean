module

public import Level.Count.Forecast.ForecastRows

/-!
# Finite propagation with a delay of three generations

A common scale c bounds every earlier forecast by c times its comparison
entry, with equality at the current generation. The comparison table was
rounded in the direction that permits the next scale to increase.
-/

@[expose] public section
namespace CollatzLocal.Narrow

structure ForecastControl (M B : ℕ → ℝ) : Prop where
  entry : 5.02 ≤ M 0 - forecastPenalty B
  nonneg : ∀ j < 3, 0 ≤ B j
  delay : ∀ j < 254, B (j + 3) ≤ M j
  step : ∀ j < 256, M j - M (j + 1) ≤ forecastE j * Real.sqrt (B j) + forecastF j

structure ForecastBounds (M B : ℕ → ℝ) : Prop where
  floor : ∀ j ≤ 256, 0.045 ≤ M j
  ratio : ∀ j, 3 ≤ j → j < 256 → 0.85 * M j ≤ M (j + 1)
  late_ratio : ∀ j, 115 ≤ j → j < 256 → 0.99925 * M j ≤ M (j + 1)
  delay : ∀ j < 254, B (j + 3) ≤ M j

/-- For the upper bound the score test is unnecessary. -/
structure ForecastCap (M B : ℕ → ℝ) : Prop where
  entry : M 0 ≤ 52
  initial : ∀ j < 3, B j ≤ 100
  delay : ∀ j < 254, B (j + 3) ≤ M j
  step : ∀ j < 256, M (j + 1) - M j ≤ forecastE j * Real.sqrt (B j) + forecastF j

variable {M B : ℕ → ℝ}

theorem forecastE_nonneg (j : ℕ) : 0 ≤ forecastE j := by
  unfold forecastE
  positivity

theorem forecastF_nonneg (j : ℕ) : 0 ≤ forecastF j := by
  unfold forecastF
  positivity

namespace ForecastControl

private theorem start (h : ForecastControl M B) (i : ℕ) :
    ForecastStart (fun j => M (min j i)) := by
  have hs (j : ℕ) (hj : j < 256) :
      M (min j i) - M (min (j + 1) i) ≤ forecastE j * Real.sqrt (B j) + forecastF j := by
    rcases le_or_gt i j with hi | hi
    · rw [min_eq_right hi, min_eq_right (by omega : i ≤ j + 1), sub_self]
      exact add_nonneg (mul_nonneg (forecastE_nonneg j) (Real.sqrt_nonneg _)) (forecastF_nonneg j)
    · rw [min_eq_left hi.le, min_eq_left (by omega : j + 1 ≤ i)]
      exact h.step j hj
  obtain ⟨he₀, he₁, he₂, hf₀, hf₁, hf₂⟩ := forecast_terms
  refine forecast_start (B := B) (by simpa using h.entry) h.nonneg ?_ ?_ ?_
  · exact (hs 0 (by decide)).trans (add_le_add (by rw [he₀]) hf₀)
  · exact (hs 1 (by decide)).trans (add_le_add (by rw [he₁]) hf₁)
  · exact (hs 2 (by decide)).trans (add_le_add (by rw [he₂]) hf₂)

private def Scaled (M : ℕ → ℝ) (j : ℕ) (c : ℝ) : Prop :=
  1 ≤ c ∧ M j = forecastY j * c ∧ ∀ i ≤ j, M i ≤ forecastY i * c

private theorem scale_start (h : ForecastControl M B) : ∃ c, Scaled M 3 c := by
  have h₀ := h.start 3
  have ha : 0.55 * M 0 ≤ M 3 := h₀.first
  have hb : 0.63 * M 1 ≤ M 3 := h₀.second
  have hc : 0.73 * M 2 ≤ M 3 := h₀.third
  have hd : 3.7877 ≤ M 3 := h₀.floor
  obtain ⟨hy₀, hy₁, hy₂, hy₃, _⟩ := ForecastLedger.initial
  refine ⟨M 3 / 3.7877, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num), one_mul]
    exact hd
  · norm_num [forecastY, hy₃]
    <;> ring
  · intro i hi
    interval_cases i <;> norm_num [forecastY, hy₀, hy₁, hy₂, hy₃]
    all_goals linarith only [ha, hb, hc, hd]

private theorem scale_step {c : ℝ} {j : ℕ} (h : ForecastControl M B)
    (hl : 3 ≤ j) (hu : j < 256) (hc : Scaled M j c) :
    forecastY (j + 1) * c ≤ M (j + 1) := by
  obtain ⟨hc, hm, hp⟩ := hc
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hy := (forecast_ypos (j - 3) (by omega)).le
  have hd : B j ≤ M (j - 3) := by
    simpa only [Nat.sub_add_cancel hl] using h.delay (j - 3) (by omega)
  have hs : Real.sqrt (B j) ≤ Real.sqrt (forecastY (j - 3)) * c := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hc₀, ?_⟩
    rw [mul_pow, Real.sq_sqrt hy]
    exact (hd.trans (hp _ (Nat.sub_le _ _))).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hc] : c ≤ c ^ 2) hy)
  have hf := le_mul_of_one_le_right (forecastF_nonneg j) hc
  have he := mul_le_mul_of_nonneg_left hs (forecastE_nonneg j)
  have hr := mul_le_mul_of_nonneg_right (forecast_row j hl hu).debit hc₀
  linarith only [hm, h.step j hu, hf, he, hr]

private theorem scales (h : ForecastControl M B) (j : ℕ) (hl : 3 ≤ j) (hu : j ≤ 256) :
    ∃ c, Scaled M j c := by
  induction j, hl using Nat.le_induction with
  | base => exact h.scale_start
  | succ j hj ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    have hy := forecast_ypos (j + 1) hu
    let d := M (j + 1) / forecastY (j + 1)
    have hcd : c ≤ d := (le_div_iff₀ hy).mpr
      ((mul_comm _ _).trans_le (h.scale_step hj (by omega) hc))
    have he : M (j + 1) = forecastY (j + 1) * d := (mul_div_cancel₀ _ hy.ne').symm
    refine ⟨d, hc.1.trans hcd, he, fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · exact he.le
    exact (hc.2.2 i (by omega)).trans
      (mul_le_mul_of_nonneg_left hcd (forecast_ypos i (by omega)).le)

theorem lower (h : ForecastControl M B) (j : ℕ) (hj : j ≤ 256) : 0.046 ≤ M j := by
  rcases le_or_gt j 3 with hl | hl
  · have hs : 3.7877 ≤ M (min 3 j) := (h.start j).floor
    rw [min_eq_right hl] at hs
    exact (by norm_num : (0.046 : ℝ) ≤ 3.7877).trans hs
  obtain ⟨c, hc⟩ := h.scales j hl.le hj
  have hf := (forecast_row (j - 1) (by omega) (by omega)).floor
  rw [Nat.sub_add_cancel (by omega)] at hf
  rw [hc.2.1]
  exact hf.trans (le_mul_of_one_le_right (forecast_ypos j hj).le hc.1)

theorem ratio_of_row (h : ForecastControl M B) {j : ℕ} {r : ℝ}
    (hl : 3 ≤ j) (hu : j < 256) (hr : r * forecastY j ≤ forecastY (j + 1)) :
    r * M j ≤ M (j + 1) := by
  obtain ⟨c, hc⟩ := h.scales j hl hu.le
  rw [hc.2.1, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hr (zero_le_one.trans hc.1)).trans (h.scale_step hl hu hc)

end ForecastControl

theorem forecast_finite (h : ForecastControl M B) : ForecastBounds M B where
  floor j hj := (by norm_num : (0.045 : ℝ) ≤ 0.046).trans (h.lower j hj)
  ratio j hl hu := h.ratio_of_row hl hu (forecast_row j hl hu).ratio
  late_ratio j hl hu := h.ratio_of_row (by omega) hu ((forecast_row j (by omega) hu).late hl)
  delay := h.delay

theorem forecast_cap (h : ForecastCap M B) :
    (∀ j ≤ 256, M j ≤ 78) ∧ (∀ j ≤ 256, B j ≤ 100) := by
  have hm (j : ℕ) (hj : j ≤ 256) : M j ≤ forecastU j ∧ M j ≤ 78 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
        have hu := ForecastLedger.initial.2.2.2.2.1
        refine ⟨?_, h.entry.trans (by norm_num)⟩
        norm_num [forecastU, hu]
        <;> linarith only [h.entry]
      | succ j =>
        have hb : B j ≤ 100 := by
          rcases lt_or_ge j 3 with hl | hl
          · exact h.initial j hl
          have hd := h.delay (j - 3) (by omega)
          rw [Nat.sub_add_cancel hl] at hd
          exact hd.trans ((ih (j - 3) (by omega) (by omega)).2.trans (by norm_num))
        have hs : Real.sqrt (B j) ≤ 10 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, hb.trans (by norm_num)⟩
        have he := mul_le_mul_of_nonneg_left hs (forecastE_nonneg j)
        have hu := forecast_upper_row j (by omega)
        have ht : M (j + 1) ≤ forecastU (j + 1) := by
          linarith only [(ih j (by omega) (by omega)).1, h.step j (by omega), he, hu.1]
        exact ⟨ht, ht.trans hu.2⟩
  refine ⟨fun j hj => (hm j hj).2, fun j hj => ?_⟩
  rcases lt_or_ge j 3 with hl | hl
  · exact h.initial j hl
  have hd := h.delay (j - 3) (by omega)
  rw [Nat.sub_add_cancel hl] at hd
  exact hd.trans ((hm (j - 3) (by omega)).2.trans (by norm_num))

end CollatzLocal.Narrow
end
