module

public import Level.Count.Forecast.ForecastLedger

/-! # Real inequalities certified by the integer forecast table -/

@[expose] public section
namespace CollatzLocal.Narrow

open ForecastLedger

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

theorem forecast_upper_row (j : ℕ) (hj : j < 256) :
    forecastU j + 10 * forecastE j + forecastF j ≤ forecastU (j + 1) ∧
    forecastU (j + 1) ≤ 78 := by
  have h := checked j hj
  rw [pass, decide_eq_true_eq] at h
  have h₁ : (u j : ℝ) + 10 * e j + f j ≤ u (j + 1) := by exact_mod_cast h.1
  have h₂ : (u (j + 1) : ℝ) ≤ 78000000000000 := by exact_mod_cast h.2.1
  unfold forecastU forecastE forecastF
  constructor <;> linarith only [h₁, h₂]

structure ForecastRow (j : ℕ) : Prop where
  floor : 0.046 ≤ forecastY (j + 1)
  ratio : 0.85 * forecastY j ≤ forecastY (j + 1)
  late : 115 ≤ j → 0.99925 * forecastY j ≤ forecastY (j + 1)
  debit : forecastY (j + 1) +
    (forecastE j * Real.sqrt (forecastY (j - 3)) + forecastF j) ≤ forecastY j

theorem forecast_row (j : ℕ) (hl : 3 ≤ j) (hj : j < 256) : ForecastRow j := by
  have h := checked j hj
  rw [pass, decide_eq_true_eq] at h
  obtain ⟨hf, hr, ha, hd, hc⟩ := h.2.2.resolve_left (not_lt.mpr hl)
  refine ⟨?_, ?_, ?_, charge hd hc⟩
  · have h₁ : (46000000000 : ℝ) ≤ y (j + 1) := by exact_mod_cast hf
    unfold forecastY
    linarith only [h₁]
  · have h₁ : 85 * (y j : ℝ) ≤ 100 * y (j + 1) := by exact_mod_cast hr
    unfold forecastY
    linarith only [h₁]
  · intro hlate
    have h₁ : 99925 * (y j : ℝ) ≤ 100000 * y (j + 1) := by
      exact_mod_cast ha.resolve_left (not_lt.mpr hlate)
    unfold forecastY
    linarith only [h₁]

theorem forecast_ypos (j : ℕ) (hj : j ≤ 256) : 0 < forecastY j := by
  rcases le_or_gt j 3 with hj' | hj'
  · obtain ⟨ha, hb, hc, hd, _⟩ := initial
    interval_cases j <;> norm_num [forecastY, ha, hb, hc, hd]
  · have h := (forecast_row (j - 1) (by omega) (by omega)).floor
    rw [Nat.sub_add_cancel (by omega)] at h
    exact lt_of_lt_of_le (by norm_num) h

theorem forecast_terms :
    forecastE 0 = 0.217702461085 ∧ forecastE 1 = 0.196355326703 ∧
    forecastE 2 = 0.190096599398 ∧ forecastF 0 ≤ 0.148207 ∧
    forecastF 1 ≤ 0.152845 ∧ forecastF 2 ≤ 0.136242 := by
  obtain ⟨_, _, _, _, _, he₀, he₁, he₂, hf₀, hf₁, hf₂⟩ := initial
  have h₀ : (f 0 : ℝ) ≤ 148207000000 := by exact_mod_cast hf₀
  have h₁ : (f 1 : ℝ) ≤ 152845000000 := by exact_mod_cast hf₁
  have h₂ : (f 2 : ℝ) ≤ 136242000000 := by exact_mod_cast hf₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [forecastE, forecastF, he₀, he₁, he₂]
  all_goals linarith only [h₀, h₁, h₂]

end CollatzLocal.Narrow
end
