module

public import Level.Count.Forecast.ForecastTail
public import Level.Count.Comparison.ErrorPrice

/-!
# Checked endpoint charges at generations 77–100

All comparisons here use the same one-step window. The discarded head
mass changes at 79 and the binomial excess drops sharply at 80.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Active

namespace ForecastEndpoint

def late (j : ℕ) := lateEdge (j+1) - lateEdge j
def early (j : ℕ) := earlyEdge (j+1) - earlyEdge j
def steps (j : ℕ) := d (j+1) - d j

def right (j : ℕ) := if j < 80 then 230000000 else 200000
def left (j : ℕ) := if j = 77 then 1570000000 else if j = 78 then 1400000000
  else if j = 79 then 1700000000 else 200000
def bits (j : ℕ) := if j < 79 then 29 else 44

def test (j : ℕ) : Bool :=
  ForecastTail.pass (late j) (steps j) (right j) &&
    ForecastTail.pass (early j) (early j - steps j) (left j) &&
    decide (steps j ≤ early j ∧
      376 * (lo j + hi j + 1) * 16 * 1000000000000 + 376 * (right j + left j) * 2 ^ bits j
        ≤ 1000 * ForecastLedger.f j * 2 ^ bits j)

def scan : ℕ → Bool
  | 0 => true
  | i + 1 => test (77 + i) && scan i

private theorem of_scan {n : ℕ} (h : scan n = true) {j : ℕ} (hl : 77 ≤ j) (hu : j < 77+n) :
    test j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (by omega : j ≤ 77+n) with rfl | lt
    · exact h.1
    · exact ih h.2 lt

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Both endpoints use a product up to the central binomial coefficient.
theorem checked {j : ℕ} (hl : 77 ≤ j) (hu : j < 101) : test j = true :=
  of_scan (n := 24) (by decide +kernel) hl hu

private theorem combine {c r l f k : ℕ} {a b : ℝ} (ha : a ≤ r / (1000000000000 : ℝ))
    (hb : b ≤ l / (1000000000000 : ℝ))
    (h : 376 * c * 16 * 1000000000000 + 376 * (r + l) * 2 ^ k ≤ 1000 * f * 2 ^ k) :
    0.376 * c * (16 / (2 : ℝ)^k) + 0.376 * (a+b) ≤ f / (1000000000000 : ℝ) := by
  have h' : (376 : ℝ) * c * 16 * 1000000000000 + 376 * ((r : ℝ) + l) * 2 ^ k ≤
      1000 * f * 2 ^ k := by exact_mod_cast h
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (by norm_num : (0 : ℝ) ≤ 0.376))).trans ?_
  field_simp
  linarith only [h']

theorem price {j : ℕ} (hl : 77 ≤ j) (hu : j < 101) :
    0.376 * (window j).card * (16 / 2 ^ bits j) + endpointCost j ≤ forecastF j := by
  have hh := checked hl hu
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨hr, hr'⟩, hs, ht⟩ := hh
  rw [card_window (by omega), endpointCost_single (by omega), endpointFee, forecastF]
  exact combine (ForecastTail.shortfall_le hr) (ForecastTail.surplus_le hs hr') ht

end ForecastEndpoint

theorem forecast_endpoint_short {j : ℕ} (hl : 77 ≤ j) (hu : j < 79) :
    0.376 * (window j).card * (16 / 2^29) + endpointCost j ≤ forecastF j := by
  simpa only [ForecastEndpoint.bits, if_pos hu] using ForecastEndpoint.price hl (by omega)

theorem forecast_endpoint {j : ℕ} (hl : 79 ≤ j) (hu : j < 101) :
    0.376 * (window j).card * (16 / 2^44) + endpointCost j ≤ forecastF j := by
  simpa only [ForecastEndpoint.bits, if_neg (not_lt.mpr hl)] using
    ForecastEndpoint.price (by omega) hu

end CollatzLocal.Narrow
end
