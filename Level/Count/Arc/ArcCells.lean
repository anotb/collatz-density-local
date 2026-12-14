module

public import Level.Count.Arc.ArcPhase

/-!
# Testing a complex row once for a whole frequency interval

The rotation in a computed row need only approximate the rotation at
the midpoint. Charge the deviation from that midpoint at the count
where it is incurred. This also applies when a computed entry is zero.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five.Residual
noncomputable section

variable {s u b n : ℕ} {A W : ℕ → ℕ → ℂ} {E : ℕ → ℕ → ℝ}
variable {a : ℤ} {c r : ℝ}

def approxPush (A W : ℕ → ℕ → ℂ) (t j : ℕ) : ℂ :=
  (if j ≤ t then A t j / 2 else 0) +
    (if j = 0 then 0 else A t (j-1) * W t (j-1) / 2)

def directFee (A : ℕ → ℕ → ℂ) (t j : ℕ) : ℝ :=
  (if j ≤ t then ‖A t j‖ / 2 else 0) +
    (if j = 0 then 0 else ‖A t (j-1)‖ / 2) + ‖A (t+1) j‖

def fee (A W : ℕ → ℕ → ℂ) (E : ℕ → ℕ → ℝ) (t j : ℕ) : ℝ :=
  min (directFee A t j) (‖approxPush A W t j - A (t+1) j‖ +
    if j = 0 then 0 else ‖A t (j-1)‖ * E t (j-1) / 2)

def feeTotal (n : ℕ) (A W : ℕ → ℕ → ℂ) (E : ℕ → ℕ → ℝ) (P : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (n+1), ‖A n j‖ * P j) +
    ∑ t ∈ range n, ∑ j ∈ range (t+2), fee A W E t j * P j

theorem residual_le_fee (x : ResidueGroup s) (A : ℕ → ℕ → ℂ)
    (t j : ℕ) (hj : j ≤ t+1) (he : ∀ k ≤ t, ‖turn x t k - W t k‖ ≤ E t k) :
    ‖residual x A t j‖ ≤ fee A W E t j := by
  rw [Five.Residual.residual, fee]
  apply le_min
  · rw [directFee]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [push]
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp [turn, AddChar.norm_apply]
  rw [add_comm ‖approxPush A W t j - A (t+1) j‖]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (approxPush A W t j) _).trans
    (add_le_add ?_ le_rfl)
  rw [push, approxPush, add_sub_add_left_eq_sub]
  split
  next => simp
  next =>
    rw [← sub_div, ← mul_sub, norm_div, norm_mul, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (he _ (by omega)) (norm_nonneg _)) (by norm_num)

theorem cost_le_feeTotal (x : ResidueGroup s) (A : ℕ → ℕ → ℂ)
    {P : ℕ → ℝ} (hp : ∀ j ≤ n, 0 ≤ P j)
    (he : ∀ t < n, ∀ k ≤ t, ‖turn x t k - W t k‖ ≤ E t k) :
    arcCost x A n P ≤ feeTotal n A W E P := by
  rw [arcCost, feeTotal]
  refine add_le_add le_rfl (sum_le_sum fun t ht => sum_le_sum fun j hj => ?_)
  have hj' := mem_range_succ_iff.mp hj
  have ht' := mem_range.mp ht
  exact mul_le_mul_of_nonneg_right (residual_le_fee x A t j hj' (he _ ht'))
    (hp _ (hj'.trans ht'))

def variation (r : ℝ) (t j : ℕ) : ℝ :=
  min 2 (44 / 7 * r * 3 ^ j / 2 ^ (t+1))

/-- A test of the midpoint rotations and a finite array only. -/
structure CellTest (s u b : ℕ) (c r : ℝ) (P : ℕ → ℝ) (limit : ℝ) where
  n : ℕ
  row : ℕ → ℕ → ℂ
  rot : ℕ → ℕ → ℂ
  err : ℕ → ℕ → ℝ
  start : row 0 0 = 1
  time : n ≤ u + 17
  mid : ∀ t < n, ∀ j ≤ t, ‖circle (angle c u b t j) - rot t j‖ ≤ err t j
  cost : feeTotal n row rot (fun t j => variation r t j + err t j) P ≤ limit

theorem CellTest.sound {P : ℕ → ℝ} {limit : ℝ}
    (T : CellTest s u b c r P limit) (hp : ∀ j ≤ T.n, 0 ≤ P j)
    (hb : (2 : ℤ) ^ 17 ∣ a + b * 3 ^ s)
    (ha : |(2 : ℝ) ^ u * a / 3 ^ s - c| ≤ r) :
    arcCost (-(2 ^ u * (a : ResidueGroup s))) T.row T.n P ≤ limit := by
  refine (cost_le_feeTotal _ _ hp ?_).trans T.cost
  intro t ht j hj
  rw [phase_eq hb (ht.trans_le T.time)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (interval_phase ha u b t j) (T.mid t ht j hj))

end
end CollatzLocal.Narrow
end
