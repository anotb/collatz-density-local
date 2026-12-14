module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Position counts for the terminal sweeps

The first 64 doublings are excluded from all positions here. Every
position from 91 up to mD + 181 is covered at least D − 91 times.
If the initial phase is shorter than 91, the unused block is placed
at the end. Each phase still uses exactly m + 1 active or filler blocks.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset

/-- A first partial block, full block, or final partial block pays for this increment. -/
def Active (m D j a : ℕ) : Prop :=
  (91 ≤ a ∧ a < j) ∨ (∃ i < m, j + i * D + 91 ≤ a ∧ a < j + (i + 1) * D) ∨
    (j < 91 ∧ j + m * D + 91 ≤ a ∧ a < (m + 1) * D - 1)

/-- There is room for the last active header when the first phase is short. -/
theorem suffix_width {D j : ℕ} (hD : 183 ≤ D) (hj : j < 91) :
    91 ≤ D - 1 - j ∧ D - 1 - j ≤ D := by omega

/-- Duration after any mandatory preliminary blocks. -/
theorem phase_duration {m D j : ℕ} (hD : 183 ≤ D) (hj : j < D) :
    64 + j + m * D + (if j < 91 then D - 1 - j else 0) ≤ 63 + D * (m + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm D m]
  split <;> omega

private def shift (r D k : ℕ) : ℕ :=
  if k ≤ r then r - k else r + D - k

private theorem shift_lt {r D k : ℕ} (hr : r < D) (hk : k < D) :
    shift r D k < D := by
  unfold shift
  split <;> omega

private theorem shift_twice {r D k : ℕ} (hr : r < D) (hk : k < D) :
    shift r D (shift r D k) = k := by
  unfold shift
  split_ifs <;> omega

private theorem active_shift {m D a k : ℕ} (hD : 183 ≤ D)
    (ha : a ∈ Ico 91 (m * D + 182)) (hk : k ∈ Ico 91 D) :
    Active m D (shift (a % D) D k) a := by
  obtain ⟨ha, ha'⟩ := mem_Ico.mp ha
  obtain ⟨hk, hk'⟩ := mem_Ico.mp hk
  have hc := Nat.mod_add_div a D
  rw [Nat.mul_comm D] at hc
  have hfull (j i : ℕ) (he : a = j + i * D + k) : Active m D j a := by
    right
    by_cases hi : i < m
    · left
      refine ⟨i, hi, by omega, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    right
    have hm := Nat.mul_le_mul_right D (Nat.le_of_not_gt hi)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold shift
  split
  · exact hfull _ (a / D) (by omega)
  · rcases Nat.eq_zero_or_pos (a / D) with hz | hz
    · rw [hz, Nat.zero_mul] at hc
      exact Or.inl ⟨ha, by omega⟩
    apply hfull _ (a / D - 1)
    rw [Nat.sub_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right D hz
    rw [Nat.one_mul] at this
    omega

noncomputable def activePhases (m D a : ℕ) : Finset ℕ := by
  classical
  exact (range D).filter fun j => Active m D j a

theorem phases_lower {m D a : ℕ} (hD : 183 ≤ D)
    (ha : a ∈ Ico 91 (m * D + 182)) : D - 91 ≤ (activePhases m D a).card := by
  classical
  have hr := Nat.mod_lt a (show 0 < D by omega)
  have hinj : Set.InjOn (shift (a % D) D) ↑(Ico 91 D) := by
    intro j hj k hk he
    have hj' := (mem_Ico.mp (show j ∈ Ico 91 D from hj)).2
    have hk' := (mem_Ico.mp (show k ∈ Ico 91 D from hk)).2
    exact (shift_twice hr hj').symm.trans
      ((congrArg (shift (a % D) D) he).trans (shift_twice hr hk'))
  have hsub : (Ico 91 D).image (shift (a % D) D) ⊆ activePhases m D a := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (shift_lt hr (mem_Ico.mp hk).2), active_shift hD ha hk⟩
  simpa only [card_image_of_injOn hinj, Nat.card_Ico] using card_le_card hsub

/-- Summing the phase inequalities preserves the full price through the extended end. -/
theorem phase_average {m D : ℕ} (hD : 183 ≤ D) (E : ℕ → ℝ)
    (hne : ∀ a ∈ Ico 91 (m * D + 182), 0 ≤ E a) :
    ((D - 91 : ℕ) : ℝ) * (∑ a ∈ Ico 91 (m * D + 182), E a) ≤
      ∑ j ∈ range D, ∑ a ∈ Ico 91 (m * D + 182),
        if j ∈ activePhases m D a then E a else 0 := by
  classical
  rw [mul_sum, sum_comm]
  refine sum_le_sum fun a ha => ?_
  have hsub : activePhases m D a ⊆ range D := filter_subset _ _
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (phases_lower hD ha)) (hne a ha)

end CollatzLocal.Narrow
end
