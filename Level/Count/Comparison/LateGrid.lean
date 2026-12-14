module

public import Mathlib.Order.Monotone.Basic

/-!
# Late date and clock windows

The first four dates are the old forecasts. Subsequent dates advance
each of the four subsequences by a factor of five fourths, rounded down.
The margins in the induction absorb all later rounding.
-/

@[expose] public section
namespace CollatzLocal.Narrow

def lateD : ℕ → ℕ
  | 0 => 211308591
  | 1 => 223107532
  | 2 => 237567146
  | 3 => 249848476
  | j + 4 => 5 * lateD j / 4

def lateR : ℕ → ℕ
  | 0 => 1172892
  | j + 1 => lateD (j + 1) / 128

def lateStep (j : ℕ) : ℕ := lateD (j + 1) - lateD j
def lateGap (j : ℕ) : ℕ := lateR (j + 1) - lateR j

theorem lateD_zero : lateD 0 = 211308591 := by rfl
theorem lateD_one : lateD 1 = 223107532 := by rfl
theorem lateD_two : lateD 2 = 237567146 := by rfl
theorem lateD_three : lateD 3 = 249848476 := by rfl
theorem lateD_quad (j : ℕ) : lateD (j + 4) = 5 * lateD j / 4 := by rfl

theorem lateR_zero : lateR 0 = 1172892 := by rfl
theorem lateR_succ (j : ℕ) : lateR (j + 1) = lateD (j + 1) / 128 := by rfl

private theorem lateD_bounds : ∀ j : ℕ,
    200000000 ≤ lateD j ∧
    105 * lateD j + 1000 ≤ 100 * lateD (j + 1) ∧
    100 * lateD (j + 1) + 1000 ≤ 107 * lateD j ∧
    116 * lateD j + 1000 ≤ 100 * lateD (j + 3)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | j + 4 => by
    have h := lateD_bounds j
    rw [show j + 4 + 1 = j + 1 + 4 by omega, show j + 4 + 3 = j + 3 + 4 by omega,
      lateD_quad j, lateD_quad (j + 1), lateD_quad (j + 3)]
    omega

theorem lateD_min (j : ℕ) : 200000000 ≤ lateD j := (lateD_bounds j).1

theorem lateD_lower (j : ℕ) : 105 * lateD j ≤ 100 * lateD (j + 1) := by
  have h := (lateD_bounds j).2.1
  omega

theorem lateD_upper (j : ℕ) : 100 * lateD (j + 1) ≤ 107 * lateD j := by
  have h := (lateD_bounds j).2.2.1
  omega

theorem lateD_three_lower (j : ℕ) : 116 * lateD j ≤ 100 * lateD (j + 3) := by
  have h := (lateD_bounds j).2.2.2
  omega

theorem lateD_four_upper (j : ℕ) : 4 * lateD (j + 4) ≤ 5 * lateD j := by
  rw [lateD_quad]
  omega

theorem lateD_lt (j : ℕ) : lateD j < lateD (j + 1) := by
  have h := (lateD_bounds j).2.1
  omega

theorem lateD_mono : StrictMono lateD := strictMono_nat_of_lt_succ lateD_lt

theorem lateR_le (j : ℕ) : 128 * lateR j ≤ lateD j := by
  cases j with
  | zero => decide
  | succ j => rw [lateR_succ]; omega

theorem lateR_growth (j : ℕ) :
    38 * lateD j ≤ 100000 * (lateR (j + 1) - lateR j) := by
  have h₁ := lateD_min j
  have h₂ := lateD_lower j
  have h₃ := lateR_le j
  rw [lateR_succ]
  omega

theorem lateR_width (j : ℕ) : 1000 * (2 * lateR j + 1) ≤ 16 * lateD j := by
  have h₁ := lateD_min j
  have h₂ := lateR_le j
  omega

theorem lateR_lt (j : ℕ) : lateR j < lateR (j + 1) := by
  have h₁ := lateD_min j
  have h₂ := lateR_growth j
  omega

theorem lateStep_bounds (j : ℕ) :
    5 * lateD j ≤ 100 * lateStep j ∧ 100 * lateStep j ≤ 7 * lateD j := by
  have h₁ := lateD_lower j
  have h₂ := lateD_upper j
  unfold lateStep
  omega

theorem lateGap_bounds (j : ℕ) :
    38 * lateD j ≤ 100000 * lateGap j ∧ 100 * lateGap j ≤ lateD j := by
  refine ⟨lateR_growth j, ?_⟩
  have h₁ := lateR_le (j + 1)
  have h₂ := lateD_upper j
  unfold lateGap
  omega

end CollatzLocal.Narrow
end
