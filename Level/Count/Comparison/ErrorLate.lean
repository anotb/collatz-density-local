module

public import Level.Count.Comparison.ErrorPrice
public import Level.Count.Comparison.ErrorMoment

/-!
# Verification of the later endpoint charges

The shift tolerance on each side determines the tilt. All exponentials
have been replaced by integer powers in the preceding estimate.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Active

namespace Endpoint

def count (j : ℕ) := d (j+1) - d j
def left (j : ℕ) := earlyEdge (j+1) - earlyEdge j
def right (j : ℕ) := lateEdge (j+1) - lateEdge j
def back (j : ℕ) := 2 * count j - left j
def fwd (j : ℕ) := right j - 2 * count j

def extra (j : ℕ) := if j < 144 then 16 * (lo j + hi j + 1) else 0

def pass (j : ℕ) : Bool :=
  let a := num (right j) (fwd j)
  let b := den (right j) (fwd j)
  let c := num (left j) (back j)
  let e := den (left j) (back j)
  decide (0 < left j ∧ left j < 2 * count j ∧ 2 * count j < right j ∧
    376 * (extra j * (b * e) + (a * e + c * b) * 2 ^ 44) * 1000000000000 ≤
      1000 * ForecastLedger.f j * (2 ^ 44 * (b * e)))

def scan : ℕ → Bool
  | 0 => true
  | i + 1 => pass (i+101) && scan i

private theorem pass_of_scan {n : ℕ} (hs : scan n = true) (j : ℕ)
    (hl : 101 ≤ j) (hu : j < n + 101) : pass j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at hs
    rcases eq_or_ne j (n+101) with rfl | hn
    · exact hs.1
    · exact ih hs.2 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
-- The kernel checks 155 exact pairs of rational powers.
theorem checked {j : ℕ} (hl : 101 ≤ j) (hu : j < 256) : pass j = true :=
  pass_of_scan (n := 155) (by decide +kernel) j hl hu

private theorem cap_sum {a b c e f x : ℕ} (hb : 0 < b) (he : 0 < e)
    (hs : 376 * (x * (b * e) + (a * e + c * b) * 2 ^ 44) * 1000000000000 ≤
        1000 * f * (2 ^ 44 * (b * e))) :
    0.376 * ((x : ℝ) / 2 ^ 44) + 0.376 * ((a : ℝ) / b + (c : ℝ) / e) ≤
      f / (1000000000000 : ℝ) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have ht : 376 * ((x : ℝ) * (b * e) + (a * e + c * b) * 2 ^ 44) * 1000000000000 ≤
      1000 * f * (2 ^ 44 * (b * e)) := by exact_mod_cast hs
  rw [← mul_add, div_add_div _ _ hb'.ne' he'.ne', div_add_div _ _ (by positivity) (by positivity),
    ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht]

theorem later_endpoint {j : ℕ} (hl : 101 ≤ j) (hu : j < 256) :
    0.376 * ((extra j : ℝ) / 2 ^ 44) + endpointCost j ≤ forecastF j := by
  have h := checked hl hu
  simp only [pass, decide_eq_true_eq] at h
  obtain ⟨hp, hb, hf, hs⟩ := h
  have hb' : 0 < back j := Nat.sub_pos_of_lt hb
  have hf' : 0 < fwd j := Nat.sub_pos_of_lt hf
  have h₁ : shortfall (count j) (right j) ≤ cap (right j) (fwd j) :=
    shortfall_cap (by omega) hf' (Nat.add_sub_of_le hf.le).symm
  have h₂ : surplus (count j) (left j) ≤ cap (left j) (back j) :=
    surplus_cap hp hb' (Nat.add_sub_of_le hb.le)
  rw [endpointCost_single (by omega : 30 ≤ j)]
  exact (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 0.376)) _).trans
    (cap_sum (den_pos _ hf') (den_pos _ hb') hs)

end Endpoint

theorem endpointCost_le {j : ℕ} (hl : 144 ≤ j) (hu : j < 256) :
    endpointCost j ≤ forecastF j := by
  simpa only [Endpoint.extra, ite_eq_right (not_lt.mpr hl), Nat.cast_zero,
    zero_div, mul_zero, zero_add] using Endpoint.later_endpoint (by omega) hu

theorem power_endpoint_le {j : ℕ} (hl : 101 ≤ j) (hu : j < 144) :
    0.376 * (window j).card * (16 / 2 ^ 44) + endpointCost j ≤ forecastF j := by
  have h := Endpoint.later_endpoint hl (by omega)
  rw [Endpoint.extra, ite_eq_left hu, ← card_window (by omega : j < 256)] at h
  push_cast at h
  exact (le_of_eq (by ring)).trans h

end CollatzLocal.Narrow
end
