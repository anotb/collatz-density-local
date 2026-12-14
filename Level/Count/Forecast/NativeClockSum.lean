module

public import Level.Count.Forecast.NativeClockDefs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log

/-!
# An integer convolution for the two clock windows

Generate the adjacent coefficients of a binomial row by exact division.
There are 86 admissible counts per row and 360 different cuts.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ClockConvolution

open Finset

def chooseAt (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseAt n k * (n - k) / (k + 1)

theorem chooseAt_spec (n k : ℕ) : chooseAt n k = n.choose k := by
  induction k with
  | zero => rw [chooseAt, Nat.choose_zero_right]
  | succ k ih =>
    rw [chooseAt, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

def step (n j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, i, w =>
    w * nativeWeight i + step n j r (i + 1) (w * (n - (i - j)) / (i - j + 1))

theorem step_spec (n j r i : ℕ) (hi : j ≤ i) :
    step n j r i (n.choose (i - j)) =
      ∑ a ∈ range r, n.choose (i + a - j) * nativeWeight (i + a) := by
  induction r generalizing i with
  | zero => simp [step]
  | succ r ih =>
    rw [step, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _),
      show i - j + 1 = i + 1 - j by omega, ih (i + 1) (by omega), sum_range_succ']
    simp only [Nat.add_zero]
    rw [Nat.add_comm]
    simp only [Nat.add_assoc, Nat.add_comm 1]

def row (n j : ℕ) : ℕ := step n j 86 434 (chooseAt n (434 - j))

theorem row_eq (n j : ℕ) (hj : j ≤ 400) :
    row n j = ∑ i ∈ Icc 434 519, n.choose (i - j) * nativeWeight i := by
  have hs : Icc 434 519 = Ico (434 : ℕ) 520 := by
    ext x
    rw [mem_Ico, mem_Icc]
    omega
  rw [row, chooseAt_spec, step_spec n j _ _ (by omega), hs, sum_Ico_eq_sum_range]

def ok (j : ℕ) : Bool :=
  let n := 1028 - (88 + Nat.log2 (3 ^ j))
  decide (nativeFloor j * 2 ^ n * 2 ^ 64 ≤ 100000 * row n j)

def scan : ℕ → Bool
  | 0 => true
  | i + 1 => ok (41 + i) && scan i

theorem at_row {m : ℕ} (h : scan m = true) {j : ℕ}
    (hl : 41 ≤ j) (hr : j < 41 + m) : ok j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases eq_or_ne j (41 + m) with rfl | hn
    · exact h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
-- The kernel checks all 360 rows with 86 terms per row.
theorem checked : scan 360 = true := by decide +kernel

theorem price {j : ℕ} (hl : 41 ≤ j) (hr : j ≤ 400) :
    nativeFloor j * 2 ^ (1028 - nativeCut j) * 2 ^ 64 ≤
      100000 * row (1028 - nativeCut j) j := by
  have h := at_row checked hl (by omega)
  simpa only [ok, Nat.log2_eq_log_two, decide_eq_true_eq, nativeCut] using h

theorem joint_of_weight
    (hw : ∀ i ∈ Icc 434 519, (nativeWeight i : ℝ) / 2 ^ (64 : ℕ) ≤ nativeSurvival i)
    {j : ℕ} (hl : 41 ≤ j) (hr : j ≤ 400) :
    (nativeFloor j : ℝ) / 100000 ≤ nativeJoint j (nativeCut j) := by
  let n := 1028 - nativeCut j
  have h : (nativeFloor j : ℝ) * 2 ^ n * 2 ^ (64 : ℕ) ≤ 100000 * (row n j : ℝ) := by
    exact_mod_cast price hl hr
  have hb : (nativeFloor j : ℝ) / 100000 ≤ (row n j : ℝ) / (2 ^ n * 2 ^ (64 : ℕ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity), ← mul_assoc, mul_comm _ (100000 : ℝ)]
    exact h
  apply hb.trans
  rw [row_eq _ _ hr, Nat.cast_sum, Finset.sum_div]
  unfold nativeJoint
  apply sum_le_sum
  intro i hi
  rw [Nat.cast_mul, ← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_left (hw i hi)
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))

end CollatzLocal.Narrow.ClockConvolution
end
