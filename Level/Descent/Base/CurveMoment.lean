module

public import Level.Descent.Crossings.Landing
public import Level.Descent.Times.Criterion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Exponential moments for the largest deviation in a binary parity word. -/

@[expose] public section
namespace CollatzLocal.Curve
open CollatzLocal.Descent hiding weight span
open CollatzLocal.Line
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

/-- Signed deviation after n shortcuts. -/
noncomputable def offset (x n : ℕ) : ℝ := 2 * (oddCount x n : ℝ) - n

noncomputable def side (s : ℝ) (n : ℕ) (z : ℝ) :=
  Real.exp (s * z - n * s ^ 2 / 2)

noncomputable def pair (s : ℝ) (n : ℕ) (z : ℝ) := side s n z + side (-s) n z

theorem side_pair (s z : ℝ) (n : ℕ) :
    side s (n + 1) (z + 1) + side s (n + 1) (z - 1) ≤ 2 * side s n z := by
  let A := s * z - n * s ^ 2 / 2 - s ^ 2 / 2
  have h1 : side s (n + 1) (z + 1) = Real.exp A * Real.exp s := by
    rw [side, ← Real.exp_add, Nat.cast_succ]
    unfold A
    congr 1
    ring
  have h2 : side s (n + 1) (z - 1) = Real.exp A * Real.exp (-s) := by
    rw [side, ← Real.exp_add, Nat.cast_succ]
    unfold A
    congr 1
    ring
  have h3 := Real.cosh_le_exp_half_sq s
  rw [Real.cosh_eq] at h3
  have he : Real.exp A * Real.exp (s ^ 2 / 2) = side s n z := by
    rw [← Real.exp_add, side]
    exact congrArg Real.exp (sub_add_cancel _ _)
  rw [h1, h2, ← mul_add, ← he]
  linarith only [mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le]

theorem moment_step (x n : ℕ) (s : ℝ) :
    pair s (n + 1) (offset x (n + 1)) + pair s (n + 1) (offset (x + 2 ^ n) (n + 1)) ≤
      2 * pair s n (offset x n) := by
  have h0 (z : ℝ) :
      pair s (n + 1) (z + 1) + pair s (n + 1) (z - 1) ≤ 2 * pair s n z := by
    unfold pair
    linarith only [side_pair s z n, side_pair (-s) z n]
  have hx : oddCount x (n + 1) = oddCount x n + advance x n % 2 := rfl
  have hh := count_step x n
  rcases Nat.mod_two_eq_zero_or_one (advance x n) with p|p
  · have h1 : offset x (n + 1) = offset x n - 1 := by
      simp only [offset, hx, p, add_zero, Nat.cast_succ]
      ring
    have h2 : offset (x + 2 ^ n) (n + 1) = offset x n + 1 := by
      simp only [offset, hh, p, Nat.sub_zero, Nat.cast_succ]
      ring
    rw [h1, h2, add_comm (pair s (n + 1) _)]
    exact h0 _
  · have h1 : offset x (n + 1) = offset x n + 1 := by
      simp only [offset, hx, p, Nat.cast_succ]
      ring
    have h2 : offset (x + 2 ^ n) (n + 1) = offset x n - 1 := by
      simp only [offset, hh, p, Nat.sub_self, add_zero, Nat.cast_succ]
      ring
    rw [h1, h2]
    exact h0 _

end CollatzLocal.Curve
end
