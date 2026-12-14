module

public import Level.Count.Forecast.ForecastPower
public import Level.Count.Forecast.ForecastPowerPrice
public import Level.Count.Forecast.ForecastEndpoint
public import Level.Count.Comparison.ActivePower
public import Level.Count.Comparison.ActiveLaw
public import Level.Count.Comparison.ErrorLate
public import Level.Count.Power.PowerMixed

/-!
# Comparing the retained energy and discarded mass to the revised prices

At generations 30 through 66 the remaining allowance after the endpoint
charge is doubled. At generations 67 through 143 the only spectral input
is the primitive fifth-power bound. The ledger checks the actual summed
band energies against the corresponding square-root coefficients.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ForecastPower

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

def Price (j : ℕ) : Prop :=
  ∃ E b : ℝ, (∀ S ∈ window j,
    BandBound (curQ j) (nextQ j) (law j (look j) (nextQ j) S) E (2 * b)) ∧
    √(0.376 * (window j).card * E) ≤ coeff j ∧
    0.376 * (window j).card * b + endpointCost j ≤ fixed j

def paid (j : ℕ) : ℕ := if j < 77 then Small.paid j 10 else ActivePower.paid j 8

def fees (j : ℕ) : Bool :=
  if j < 67 then
    decide (105 * ForecastLedger.e j ≤ 100 * e j ∧
      376 * (lo j + hi j + 1) * ForecastExact.b j +
        1000 * 100000000 * ForecastLedger.f j ≤ 1000 * 100000000 * f j)
  else
    decide (376 * (lo j + hi j + 1) * paid j ≤ 1000 * e j ^ 2)

def feeScan : ℕ → Bool
  | 0 => true
  | n+1 => fees (n + 30) && feeScan n

private theorem fees_of_scan {j n : ℕ} (h : feeScan n = true) (hl : 30 ≤ j) (hu : j < n + 30) :
    fees j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [feeScan, Bool.and_eq_true] at h
    rcases eq_or_ne j (n + 30) with rfl | h'
    · exact h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- The retained energy uses integer fourth powers on every conductor band.
theorem fees_checked {j : ℕ} (hl : 30 ≤ j) (hu : j < 144) : fees j = true :=
  fees_of_scan (n := 114) (by decide +kernel) hl hu

variable {j : ℕ}

private theorem of_ref {E b : ℝ} (hl : 30 ≤ j)
    (he : BandBound (curQ j) (nextQ j) (refDensity (nextQ j)) E (2 * b))
    (hc : √(0.376 * (window j).card * E) ≤ coeff j)
    (hf : 0.376 * (window j).card * b + endpointCost j ≤ fixed j) : Price j := by
  refine ⟨E, b, fun S _ => ?_, hc, hf⟩
  rwa [look_zero hl, law_zero]

private theorem initial_price (hj : j < 30) (hp : ErrorPrice j) : Price j := by
  rw [Price, coeff_old (by omega), fixed_eq (Or.inl hj)]
  exact hp

private theorem intermediate_price (hl : 30 ≤ j) (hu : j < 67) (hp : BandPrice j) :
    Price j := by
  have h := fees_checked hl (by omega)
  rw [fees, ite_eq_left hu, decide_eq_true_eq] at h
  have h₁ : (105 : ℝ) * ForecastLedger.e j ≤ 100 * e j := by exact_mod_cast h.1
  have h₂ : (376 : ℝ) * ((lo j + hi j + 1 : ℕ) : ℝ) * ForecastExact.b j +
      1000 * 100000000 * ForecastLedger.f j ≤ 1000 * 100000000 * f j := by
    exact_mod_cast h.2
  rw [← card_window (by omega : j < 256)] at h₂
  obtain ⟨E, he, hc⟩ := hp
  refine of_ref hl he (hc.trans ?_) ?_
  · unfold forecastE coeff
    linarith only [h₁]
  have hf := forecast_endpoint_early (by omega : j < 77)
  unfold forecastF at hf
  unfold fixed
  linarith only [h₂, hf]

private theorem paid_bound (hl : 67 ≤ j) (hu : j < 144) :
    √(0.376 * (window j).card * (paid j / (1000000000000000000000000 : ℝ))) ≤ coeff j := by
  have h := fees_checked (by omega) hu
  rw [fees, ite_eq_right (not_lt.mpr hl), decide_eq_true_eq] at h
  have hc : (376 : ℝ) * ((lo j + hi j + 1 : ℕ) : ℝ) * paid j ≤
      1000 * (e j : ℝ) ^ 2 := by exact_mod_cast h
  rw [← card_window (by omega : j < 256)] at hc
  unfold coeff
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hc]⟩

theorem power_price (hprim : Primitive) (hl : 67 ≤ j) (hu : j < 144) : Price j := by
  have hc := paid_bound hl hu
  rcases lt_or_ge j 77 with hj | hj
  · rw [paid, ite_eq_left hj] at hc
    obtain ⟨he, hd⟩ := Small.bounds hprim hl hj
    exact of_ref (by omega) he hc (by rwa [fixed_eq (Or.inr hl)])
  rw [paid, ite_eq_right (not_lt.mpr hj)] at hc
  have hp : UnmarkedPower := fun s hs x hx => hprim s (by omega) x hx
  rcases lt_or_ge j 79 with hk | hk
  · have he := ActivePower.paid_short (by
      intro m n q H W hmn hn hH hs hw hd hlo
      exact error_power_short hp hmn hn hH hs hw hd hlo) hj hk
    exact of_ref (by omega) he hc (by
      rw [fixed_eq (Or.inr hl)]
      exact forecast_endpoint_short hj hk)
  have he := ActivePower.paid_long (by
    intro m n q H W hmn hn hH hs hw hd hlo
    exact error_power hp hmn hn hH hs hw hd hlo) hk hu
  refine of_ref (by omega) he hc ?_
  rw [fixed_eq (Or.inr hl)]
  rcases lt_or_ge j 101 with h | h
  · exact forecast_endpoint hk h
  exact power_endpoint_le h hu

theorem all_prices (ha : ∀ j < 30, ErrorPrice j) (hb : ∀ j, 30 ≤ j → j < 67 → BandPrice j)
    (hprim : Primitive) (j : ℕ) (hj : j < 144) : Price j := by
  rcases lt_or_ge j 30 with h | h
  · exact initial_price h (ha j h)
  rcases lt_or_ge j 67 with h' | h'
  · exact intermediate_price h h' (hb j h h')
  exact power_price hprim h' hj

theorem primitive_of_mixed (h : MixedProfile) : Primitive := by
  intro s hs x hx
  have hu : unmarkedWeight s ≤ mixedWeight s := le_max_left _ _
  have hd := one_div_le_one_div_of_le (pow_pos (unmarkedWeight_pos s) 2)
    (pow_le_pow_left₀ (unmarkedWeight_pos s).le hu 2)
  exact (h.squared s x hx).trans (hd.trans ((unmarkedWeight_fifths hs).2.trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))))

end CollatzLocal.Narrow.ForecastPower
end
