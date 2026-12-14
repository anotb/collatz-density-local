module

public import Level.Count.Forecast.NativeClockDefs
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Exact lower weights in the second clock window

Waiting for the next success after count k gives the difference of two
binomial cumulative probabilities. The certificate advances the two
endpoint rows together and checks all 86 packed numerators against that
difference using integer arithmetic.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset

set_option exponentiation.threshold 4000

private def clockSum (n k : ℕ) : ℕ := ∑ j ∈ range (k + 1), n.choose j

private theorem clockSum_next (n k : ℕ) :
    clockSum n (k + 1) = clockSum n k + n.choose (k + 1) := by
  rw [clockSum, sum_range_succ, clockSum]

private theorem clockSum_pascal (n k : ℕ) :
    clockSum (n + 1) k + n.choose k = 2 * clockSum n k := by
  induction k with
  | zero => simp [clockSum]
  | succ k ih =>
    rw [clockSum_next, clockSum_next n k, Nat.choose_succ_succ']
    omega

private noncomputable def clockCDF (n k : ℕ) : ℝ := (clockSum n k : ℝ) / 2 ^ n

private theorem clockCDF_step (n k : ℕ) :
    (n.choose k : ℝ) / 2 ^ (n + 1) = clockCDF n k - clockCDF (n + 1) k := by
  have he : (clockSum (n + 1) k : ℝ) + n.choose k = 2 * clockSum n k := by
    exact_mod_cast clockSum_pascal n k
  rw [clockCDF, clockCDF, pow_succ]
  field_simp
  linarith only [he]

private theorem clock_survival (n l k : ℕ) :
    (∑ u ∈ Ioc n (n + l), (↑((u - 1).choose k) : ℝ) / 2 ^ u) =
      clockCDF n k - clockCDF (n + l) k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have he : Ioc n (n + (l + 1)) = insert (n + l + 1) (Ioc n (n + l)) := by
      ext u
      simp only [mem_Ioc, mem_insert]
      omega
    have hn : n + l + 1 ∉ Ioc n (n + l) := fun h => by
      have := (mem_Ioc.mp h).2
      omega
    rw [he, sum_insert hn, ih, Nat.add_sub_cancel, clockCDF_step, Nat.add_assoc]
    ring

private theorem nativeSurvival_eq (i : ℕ) :
    nativeSurvival i =
      clockCDF 3059 (2043 - i) - clockCDF 3195 (2043 - i) := by
  have he : Icc 3060 3195 = Ioc 3059 (3059 + 136) := by
    ext u
    rw [mem_Ioc, mem_Icc]
    omega
  rw [nativeSurvival, he, clock_survival]

private def clockNext (n k c : ℕ) : ℕ := c * (n - k) / (k + 1)

private theorem clockNext_eq (n k : ℕ) :
    clockNext n k (n.choose k) = n.choose (k + 1) := by
  rw [clockNext, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def clockCheck : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | r + 1, k, x, c, y, d =>
    let a := clockNext 3059 k c
    let b := clockNext 3195 k d
    (decide (k < 1524) ||
      decide (nativeWeight (2043 - k) * 2 ^ 3195 + y * 2 ^ 64 ≤ x * 2 ^ 136 * 2 ^ 64)) &&
      clockCheck r (k + 1) (x + a) a (y + b) b

private theorem clockCheck_spec (r k : ℕ)
    (h : clockCheck r k (clockSum 3059 k) (Nat.choose 3059 k)
      (clockSum 3195 k) (Nat.choose 3195 k) = true)
    (j : ℕ) (hj : 1524 ≤ j) (lo : k ≤ j) (hi : j < k + r) :
    nativeWeight (2043 - j) * 2 ^ 3195 + clockSum 3195 j * 2 ^ 64 ≤
      clockSum 3059 j * 2 ^ 136 * 2 ^ 64 := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rw [clockCheck] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, clockNext_eq,
      ← clockSum_next] at h
    rcases lo.eq_or_lt with rfl | hlt
    · exact h.1.resolve_left (Nat.not_lt.mpr hj)
    · exact ih (k + 1) h.2 hlt (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem clockChecked : clockCheck 1610 0 1 1 1 1 = true := by decide +kernel

private theorem native_weight_nat (i : ℕ) (hi : i ∈ Icc 434 519) :
    nativeWeight i * 2 ^ 3195 + clockSum 3195 (2043 - i) * 2 ^ 64 ≤
      clockSum 3059 (2043 - i) * 2 ^ 136 * 2 ^ 64 := by
  have h : clockCheck 1610 0 (clockSum 3059 0) (Nat.choose 3059 0)
      (clockSum 3195 0) (Nat.choose 3195 0) = true := by
    simpa only [clockSum, zero_add, sum_range_one, Nat.choose_zero_right] using clockChecked
  rw [mem_Icc] at hi
  have hh := clockCheck_spec 1610 0 h (2043 - i) (by omega) (Nat.zero_le _) (by omega)
  rwa [show 2043 - (2043 - i) = i by omega] at hh

/-- The packed weight is a lower bound for the probability of the full waiting-time window. -/
theorem nativeWeight_le (i : ℕ) (hi : i ∈ Icc 434 519) :
    (nativeWeight i : ℝ) / 2 ^ (64 : ℕ) ≤ nativeSurvival i := by
  have scale (x : ℝ) : x / 2 ^ (3059 : ℕ) = x * 2 ^ 136 / 2 ^ 3195 := by
    rw [show (2 : ℝ) ^ 3195 = 2 ^ 3059 * 2 ^ 136 from pow_add _ 3059 136,
      mul_div_mul_right _ _ (by positivity)]
  rw [nativeSurvival_eq, clockCDF, clockCDF, scale, ← sub_div,
    div_le_div_iff₀ (by positivity) (by positivity), sub_mul, le_sub_iff_add_le]
  exact_mod_cast native_weight_nat i hi

end CollatzLocal.Narrow
end
