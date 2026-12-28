module

public import Level.Five.GateNarrowForecastPower
public import Level.Five.GateNarrowForecastClockStart

/-! Restart the power ledger at generation 30, carrying three prior ratios.
    The cap is independent of the lower restart and begins at 25. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Restart
open ForecastPower

def Lower30 (m : ℕ → ℝ) : Prop :=
  forecastY 30 ≤ m 30 ∧
    ∀ i, 27 ≤ i → i < 30 → m i * forecastY 30 ≤ m 30 * forecastY i

def Upper25 (m b : ℕ → ℝ) : Prop :=
  m 25 ≤ 71 ∧ ∀ i, 25 ≤ i → i < 28 → b i ≤ 100

structure Bounds (M B : ℕ → ℝ) : Prop where
  delay : ∀ j, 25 ≤ j → j < 254 → B (j + 3) ≤ M j
  step : ∀ j, 25 ≤ j → j < 144 → |M (j + 1) - M j| ≤ coeff j * Real.sqrt (B j) + fixed j

namespace Bounds
variable {M B : ℕ → ℝ}

private theorem charge {v w a b p : ℕ} (h : w + b ≤ v)
    (hs : a ^ 2 * p ≤ 1000000000000 * (v - (w + b)) ^ 2) :
    (w : ℝ) / 1000000000000 + ((a : ℝ) / 1000000000000 *
      Real.sqrt ((p : ℝ) / 1000000000000) + (b : ℝ) / 1000000000000) ≤
      (v : ℝ) / 1000000000000 := by
  have hu : (a : ℝ) ^ 2 * p ≤
      1000000000000 * ((v - (w + b) : ℕ) : ℝ) ^ 2 := by exact_mod_cast hs
  have hl : (a : ℝ) * Real.sqrt ((p : ℝ) / 1000000000000) ≤
      ((v - (w + b) : ℕ) : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hu]
  rw [Nat.cast_sub h, Nat.cast_add] at hl
  linarith only [hl]

private theorem lower_pos (j : ℕ) (hj : j ≤ 144) : 0 < lower j := by
  cases j with
  | zero =>
    have hu := ForecastLedger.initial.1
    norm_num [lower, y, hu]
  | succ j =>
    have h := checked j hj
    rw [pass, decide_eq_true_eq] at h
    have hv : (30000000000 : ℝ) ≤ y (j + 1) := by exact_mod_cast h.2.2.1
    unfold lower
    linarith only [hv]

private theorem debit (j : ℕ) (hl : 3 ≤ j) (hj : j < 144) :
    lower (j + 1) + (coeff j * Real.sqrt (lower (j - 3)) + fixed j) ≤ lower j := by
  have h := checked j hj
  rw [pass, decide_eq_true_eq] at h
  obtain ⟨h₁, h₂⟩ := h.2.2.2.resolve_left (not_lt.mpr hl)
  exact charge h₁ h₂

private def Scaled (M : ℕ → ℝ) (j : ℕ) (c : ℝ) : Prop :=
  1 ≤ c ∧ M j = lower j * c ∧ ∀ i, 27 ≤ i → i ≤ j → M i ≤ lower i * c

theorem lower_eq {j : ℕ} (h : j ≤ 30) : lower j = forecastY j := by
  unfold lower forecastY
  rcases h.eq_or_lt with rfl | h
  · rw [show y 30 = ForecastLedger.y 30 by decide +kernel]
  rw [y, ite_eq_left h]

private theorem scale_start (h₀ : Lower30 M) : ∃ c, Scaled M 30 c := by
  have hp := forecast_ypos 30 (by decide)
  have he : M 30 = forecastY 30 * (M 30 / forecastY 30) := (mul_div_cancel₀ _ hp.ne').symm
  refine ⟨M 30 / forecastY 30, ?_, ?_, fun i hi hu => ?_⟩
  · rw [le_div_iff₀ hp, one_mul]
    exact h₀.1
  · rw [lower_eq le_rfl, ← he]
  rw [lower_eq hu]
  rcases hu.eq_or_lt with rfl | hu
  · exact he.le
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm (forecastY i)]
  exact h₀.2 i hi hu

private theorem scale_step {c : ℝ} {j : ℕ} (h : Bounds M B)
    (hl : 30 ≤ j) (hu : j < 144) (hc : Scaled M j c) :
    lower (j + 1) * c ≤ M (j + 1) := by
  obtain ⟨hc, hm, hp⟩ := hc
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hy := (lower_pos (j - 3) (by omega)).le
  have hd : B j ≤ M (j - 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 3 ≤ j)] using h.delay (j - 3) (by omega) (by omega)
  have hs : Real.sqrt (B j) ≤ Real.sqrt (lower (j - 3)) * c := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hc₀, ?_⟩
    rw [mul_pow, Real.sq_sqrt hy]
    exact (hd.trans (hp _ (by omega) (Nat.sub_le _ _))).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hc] : c ≤ c ^ 2) hy)
  have hf := le_mul_of_one_le_right (fixed_nonneg j) hc
  have he := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
  have hr := mul_le_mul_of_nonneg_right (debit j (by omega) hu) hc₀
  have hs₀ := h.step j (by omega) hu
  rw [abs_sub_comm] at hs₀
  have hd₀ := (le_abs_self _).trans hs₀
  linarith only [hm, hd₀, hf, he, hr]

private theorem scales (h : Bounds M B) (h₀ : Lower30 M) (j : ℕ) (hl : 30 ≤ j) (hu : j ≤ 144) :
    ∃ c, Scaled M j c := by
  induction j, hl using Nat.le_induction with
  | base => exact scale_start h₀
  | succ j hj ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    have hy := lower_pos (j + 1) hu
    let d := M (j + 1) / lower (j + 1)
    have hcd : c ≤ d := (le_div_iff₀ hy).mpr
      ((mul_comm _ _).trans_le (h.scale_step hj (by omega) hc))
    have he : M (j + 1) = lower (j + 1) * d := (mul_div_cancel₀ _ hy.ne').symm
    refine ⟨d, hc.1.trans hcd, he, fun i h₁ hi => ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · exact he.le
    exact (hc.2.2 i h₁ (by omega)).trans
      (mul_le_mul_of_nonneg_left hcd (lower_pos i (by omega)).le)

theorem scaled (h : Bounds M B) (h₀ : Lower30 M) (j : ℕ) (hl : 30 ≤ j) (hu : j ≤ 144) :
    ∃ c : ℝ, 1 ≤ c ∧ M j = lower j * c ∧ ∀ i, 27 ≤ i → i ≤ j → M i ≤ lower i * c :=
  h.scales h₀ j hl hu

theorem start (h : Bounds M B) (h₀ : Lower30 M) :
    0.031 ≤ M 144 ∧ ∀ j, 141 ≤ j → j < 144 → M j ≤ 1.2 * M 144 := by
  obtain ⟨c, hc, hm, hp⟩ := h.scales h₀ 144 (by decide) le_rfl
  have hc₀ := zero_le_one.trans hc
  refine ⟨?_, ?_⟩
  · rw [hm]
    refine le_trans ?_ (le_mul_of_one_le_right (lower_pos 144 le_rfl).le hc)
    norm_num [lower, endpoint.1]
  · intro j hl hu
    have hz : 5 * y j ≤ 6 * y 144 := by
      obtain ⟨_, _, h₁, h₂, h₃⟩ := endpoint
      interval_cases j <;> assumption
    have hz' : (5 : ℝ) * y j ≤ 6 * y 144 := by exact_mod_cast hz
    rw [hm]
    refine (hp j (by omega) hu.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hc₀
    unfold lower
    linarith only [hz']

theorem cap (h : Bounds M B) (h₀ : Upper25 M B) : ClockStart M 78 := by
  have hm (j : ℕ) (hl : 25 ≤ j) (hj : j ≤ 144) : M j ≤ upper j ∧ M j ≤ 78 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases hl.eq_or_lt with he | hl
      · subst j
        have hu : u 25 = 71952947174804 := by decide +kernel
        refine ⟨h₀.1.trans ?_, h₀.1.trans (by norm_num)⟩
        norm_num [upper, hu]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have hb : B j ≤ 100 := by
        rcases lt_or_ge j 28 with he | he
        · exact h₀.2 j (by omega) he
        have hd := h.delay (j - 3) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hd
        exact hd.trans ((ih (j - 3) (by omega) (by omega) (by omega)).2.trans (by norm_num))
      have hs : Real.sqrt (B j) ≤ 10 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, hb.trans (by norm_num)⟩
      have he := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
      have hu := upper_row j (by omega)
      have ht : M (j + 1) ≤ upper (j + 1) := by
        linarith only [(ih j (by omega) (by omega) (by omega)).1,
          (le_abs_self _).trans (h.step j (by omega) (by omega)), he, hu.1]
      exact ⟨ht, ht.trans hu.2⟩
  exact ⟨by norm_num, (hm 144 (by decide) le_rfl).2,
    fun j hl hj => (hm j (by omega) hj.le).2.trans (by norm_num)⟩

theorem normalized (h : Bounds M B) (hs : Lower30 M) :
    ClockStart M (M 144 + ForecastSetup.extra M) := by
  have hx : 0 ≤ ForecastSetup.extra M := le_max_left _ _
  refine ⟨?_, le_add_of_nonneg_right hx, fun j hl hu => ?_⟩
  · exact sub_le_iff_le_add'.mp (le_max_right 0 (0.046 - M 144))
  exact ((h.start hs).2 j hl hu).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) (by norm_num))

#print axioms start
#print axioms scaled
#print axioms cap
#print axioms normalized

end Bounds
end CollatzLocal.Narrow.DensityRoute.Port.Restart
end
