module

public import ClockFinish

/-!
# The shorter date inside the existing observation period

Keep the wide ledger at its own final date J. It can pay every block
used before the shorter date j, since j ≤ J. The remaining allowance
also covers the smaller final window.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock

open Finset CollatzPosDens.Level.FixedTime Five Active
open Book (stopped)
variable {A : Finset BWord} {α : BWord → ℝ} {N t j J b : ℕ} {c : Design}

structure Date (c : Design) (N t j : ℕ) : Prop where
  level : 1194 ≤ crossingLevel N t
  index : j < 253
  low : d (j+3) ≤ horizon c N t
  high : horizon c N t ≤ d (j+4)

theorem horizon_le (N t : ℕ) :
    crossingLevel N t + c.E + 1 ≤ clockGamma * horizon c N t := by
  rw [mul_comm, ← div_le_iff₀ clockGamma_pos]
  exact Nat.le_ceil _

theorem date_exists (hL : 1194 ≤ crossingLevel N t) (hU : crossingLevel N t ≤ 149999994)
    (hb : b ≤ 252) (hd : 0.416 * (d (b+3) : ℝ) ≤ crossingLevel N t + c.E + 1) :
    ∃ j ≥ b, Date c N t j := by
  have ht : d (b+3) ≤ horizon c N t := by
    have he := (mul_le_mul_of_nonneg_right clockGamma_bounds.2.le
      (Nat.cast_nonneg (d (b+3)))).trans (hd.trans (horizon_le N t))
    exact Nat.cast_le.mp (le_of_mul_le_mul_left he clockGamma_pos)
  have hu : horizon c N t ≤ d 256 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ clockGamma_pos, Mid.final_date]
    push_cast
    linarith only [hU,clockGamma_bounds.1,show (c.E : ℝ) ≤ 51999 by exact_mod_cast c.high]
  have hex : ∃ j, b ≤ j ∧ horizon c N t ≤ d (j+4) := ⟨252,hb,hu⟩
  let j := Nat.find hex
  obtain ⟨hl,hh⟩ : b ≤ j ∧ horizon c N t ≤ d (j+4) := Nat.find_spec hex
  have hj : j ≤ 252 := Nat.find_min' hex ⟨hb,hu⟩
  refine ⟨j,hl,hL,by omega,?_,hh⟩
  rcases hl.eq_or_lt with he | he
  · rwa [← he]
  have hmin := Nat.find_min hex (show j - 1 < j by omega)
  rw [show j-1+4 = j+3 by omega] at hmin
  exact le_of_not_gt fun h => hmin ⟨by omega,h.le⟩


theorem Date.lt (a : Date c N t j) : d j < horizon c N t :=
  (d_lt (by have := a.index; omega)).trans_le
    ((d_le (show j+1 ≤ j+3 by omega) (by have := a.index; omega)).trans a.low)

theorem Date.precision (a : Date c N t j) : horizon c N t - d j ≤ nextQ j :=
  Nat.sub_le_sub_right a.high _

theorem Date.wider (a : Date c N t j) (hU : crossingLevel N t ≤ 149999994) :
    ∃ J ≥ j, Wide.Date N t J := by
  have hu : Wide.horizon N t ≤ d 256 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ clockGamma_pos, Mid.final_date]
    push_cast
    linarith only [hU,clockGamma_bounds.1]
  have hex : ∃ J, j ≤ J ∧ Wide.horizon N t ≤ d (J+4) := ⟨252,by have := a.index;omega,hu⟩
  let J := Nat.find hex
  obtain ⟨hl,hh⟩ : j ≤ J ∧ Wide.horizon N t ≤ d (J+4) := Nat.find_spec hex
  have hj : J ≤ 252 := Nat.find_min' hex ⟨by have := a.index;omega,hu⟩
  refine ⟨J,hl,a.level,by omega,?_,hh⟩
  rcases hl.eq_or_lt with he | he
  · exact he ▸ a.low.trans (le_wide c N t)
  have hmin := Nat.find_min hex (show J - 1 < J by omega)
  rw [show J-1+4 = J+3 by omega] at hmin
  exact le_of_not_gt fun h => hmin ⟨by omega,h.le⟩

private theorem bill_mono (J : ℕ) : Monotone (Wide.bill J) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Wide.bill]
  exact Nat.le_add_right _ _

private theorem last_le (hl : j ≤ J) (hu : J < 253) : Book.lastCharge j ≤ Book.lastCharge J := by
  induction J, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    have h := grid (by omega : i < 256)
    exact (ih (by omega)).trans (Nat.add_le_add
      (Nat.add_le_add (min_le_min h.lo_le le_rfl) h.hi_le) le_rfl)

theorem bill_bound (hl : j ≤ J) (hu : J < 253) :
    0.376 * (Wide.bill J j : ℝ) + 0.376 * Book.lastCharge j ≤ 1029134.184 := by
  rw [← mul_add]
  refine le_trans ?_ (Wide.grid_data hu).2
  exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (bill_mono J hl))
    (Nat.cast_le.mpr (last_le hl hu))) (by norm_num)

#print axioms date_exists
#print axioms Date.wider
#print axioms bill_bound
end CollatzLocal.Narrow.Fourth.JointClock
end
