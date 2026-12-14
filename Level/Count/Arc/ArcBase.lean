module

public import Level.Count.Base.GateDefectMain

/-!
# Time characters on the primitive Syracuse transform

A mark on the time of the last one normally stops the recurrence at the
last one. For a time character the choice `2 / z - 1` continues the same
recurrence past this boundary. Thus all terminal and residual terms can
use the same count grouping as for the transform without a mark.
-/

@[expose] public section

namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five Five.Marked Five.Residual

noncomputable section

variable {s : ℕ} {z : ℂ}

/-- The joint transform, with the spatial sign convention of `refLawDft`. -/
def clock (z : ℂ) (s : ℕ) (x : ResidueGroup s) : ℂ :=
  dft s x (fun n => z ^ n)

def after (z : ℂ) : ℂ := 2 / z - 1

def future (z : ℂ) (x : ResidueGroup s) (t j : ℕ) : ℂ :=
  continuation s t j x (fun n => z ^ n) * after z ^ (j-s)

theorem mark_bounded (hz : ‖z‖ = 1) : Bounded (fun n => z ^ n) :=
  fun n => by simp [norm_pow, hz]

theorem clock_unit (hz : ‖z‖ = 1) (s : ℕ) (x : ResidueGroup s) :
    ‖clock z s x‖ ≤ 1 :=
  (mark_bounded hz).norm_dft_le_one s x

theorem clock_shift (z : ℂ) (s t : ℕ) (x : ResidueGroup s) :
    dft s x (shift t (fun n => z ^ n)) = z ^ t * clock z s x := by
  unfold clock dft core
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  simp only [term, shift, pow_add]
  ring

theorem future_first (z : ℂ) (x : ResidueGroup s) :
    future z x 0 0 = clock z s x := by
  simp [future, continuation, clock, dft]

theorem future_before (z : ℂ) (x : ResidueGroup s) (t j : ℕ) (hj : j ≤ s) :
    future z x t j =
      z ^ t * clock z (s - j)
        (residueReduction (Nat.sub_le s j) (x * ((2 : ResidueGroup s)⁻¹) ^ t)) := by
  rw [future, Nat.sub_eq_zero_of_le hj, pow_zero, mul_one, continuation_eq hj, clock_shift]

theorem future_after (z : ℂ) (x : ResidueGroup s) (t j : ℕ) (hj : s ≤ j) :
    future z x t j = z ^ t * after z ^ (j - s) := by
  simp [future, continuation, Nat.sub_eq_zero_of_le hj, shift]

theorem future_step (hz : ‖z‖ = 1) (x : ResidueGroup s) (t j : ℕ) :
    2 * future z x t j =
      future z x (t+1) j + turn x t j * future z x (t+1) (j+1) := by
  rcases lt_or_ge j s with hj | hj
  · have he : s - j = s - (j + 1) + 1 := by omega
    have ha : 3 ^ j * (x * 2⁻¹ ^ t) * 2⁻¹ = 3 ^ j * (x * 2⁻¹ ^ (t + 1)) := by
      rw [pow_succ, mul_assoc, mul_assoc]
    have hb : 3 * (3 ^ j * (x * 2⁻¹ ^ (t + 1))) = 3 ^ (j + 1) * (x * 2⁻¹ ^ (t + 1)) := by
      rw [pow_succ' (3 : ResidueGroup s) j, mul_assoc]
    simp only [future, Nat.sub_eq_zero_of_le hj.le, Nat.sub_eq_zero_of_le hj,
      pow_zero, mul_one, continuation, turn, he]
    have hh := cut_step s (s - (j+1)) (3 ^ j * (x * 2⁻¹ ^ t)) ((mark_bounded hz).shift t)
    simp only [ha, hb, shift_shift] at hh
    exact hh
  · rw [future_after z x t j hj, future_after z x _ j hj, turn_after x t hj,
        future_after z x _ _ (show s ≤ j+1 by omega),
        show j+1-s = j-s+1 by omega, pow_succ, pow_succ]
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    have h : z * after z = 2 - z := by
      unfold after
      field_simp
    linear_combination -z ^ t * after z ^ (j-s) * h

/-- A bound at one depth holds at all larger depths at the same time frequency. -/
theorem clock_mono (hz : ‖z‖ = 1) {d : ℕ} {C : ℝ}
    (h : ∀ x : ResidueGroup d, IsUnit x → ‖clock z d x‖ ≤ C)
    (hds : d ≤ s) (x : ResidueGroup s) (hx : IsUnit x) : ‖clock z s x‖ ≤ C := by
  induction s, hds using Nat.le_induction with
  | base => exact h x hx
  | succ s _ ih =>
    have hs := first_letter (s+1) s x (mark_bounded hz)
    have ht := hasSum_geometric_two' C
    rw [clock, dft, ← hs.tsum_eq]
    refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
      ((hs.summable.norm.tsum_le_tsum ?_ ht.summable).trans_eq ht.tsum_eq)
    intro n
    rw [letter, norm_mul, norm_mul, AddChar.norm_apply, mul_one, norm_inv, norm_pow,
      Complex.norm_ofNat, ← pow_one (3 : ResidueGroup (s + 1)), core_reduce, clock_shift,
      norm_mul, norm_pow, hz, one_pow, one_mul]
    refine (mul_le_mul_of_nonneg_left (ih _ ((unit_shift hx _).map _))
      (by positivity : (0 : ℝ) ≤ (2 ^ (n + 1))⁻¹)).trans_eq ?_
    rw [pow_succ, mul_inv_rev]
    ring

end
end CollatzLocal.Narrow
end
