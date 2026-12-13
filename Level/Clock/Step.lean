module

public import Level.Clock.Signed
public import Level.Family.Kept

/-!
# Accumulated excess with an earlier prefix

Up to the first length above 2^46 the old bound suffices. From that
point on the increase per block is at most 0.062 times the reference
mass times the square root of the current length.
-/

@[expose] public section
namespace CollatzLocal.Gate.Fine

open Finset CollatzPosDens.Level.FixedTime
open CollatzLocal.Five LateMoment LateSchedule LatePrices
open CollatzLocal.Gate.Smooth

variable {t j : ℕ}

theorem fine_increment (ht : 1 ≤ t) (hM : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hl : (2 : ℝ) ^ 46 ≤ lateLength j) (hj : Middle j) (hn : Middle (j + 1)) :
    value t (j + 1) ≤ value t j + 0.062 * masses t 1 * root j := by
  have hl' : (2 : ℝ) ^ 46 ≤ lateLength (j+1) :=
    hl.trans (Nat.cast_le.mpr (late_bounds j).2.1.le)
  have hp := root_pos j
  have hb := b_pos hM.base
  have h₀ : ∑ u ∈ parents j, two t j u * level j u ≤ value t j +
      55 * root j * E j (masses t j) :=
    marker_transfer (by positivity) (fun _ hu => level_range hj hu) fun _ hw => hs.direct hw
  have h₁ := mul_le_mul_of_nonneg_left
    (Fine.pair_linear ht hM hs hl hj hn (w := tangent j) (fun _ _ => slope_range _ _)) hp.le
  have h₂ := mul_le_mul_of_nonneg_left
    (Fine.single_linear ht hM hl' hn (w := tangent (j + 1)) (fun _ _ => slope_range _ _))
    (root_pos (j + 1)).le
  have h₃ := mul_le_mul_of_nonneg_left (pair_square ht hM hj hn)
    (by positivity : 0 ≤ root j / 4)
  have h₄ := mul_le_mul_of_nonneg_left (E_le j hM.base (hM.mass_le j)) hp.le
  have h₅ := mul_le_mul_of_nonneg_left (root_upper j) hb.le
  have h₆ := mul_le_mul_of_nonneg_left (hM.stable_next (j + 1)).2
    (by linarith only [root_lower j, hp] : 0 ≤ root (j + 1) - root j)
  change (root (j + 1) - root j) * masses t (j+2) ≤ _ at h₆
  linarith only [sum_step t j, h₀, h₁, h₂, h₃, h₄, h₅, h₆, mul_pos hb hp]


theorem fine_value (ht : 1 ≤ t) (hM : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hj : (lateLength j : ℝ) < 2 ^ 65) :
    value t j ≤ (1.07 * root j + 10200000) * masses t 1 := by
  have start (i : ℕ) (hi : (lateLength i : ℝ) ≤ 1.120001 * 2 ^ 46) :
      value t i ≤ (1.07 * root i + 10200000) * masses t 1 := by
    have hr : root i ≤ 8900000 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, by linarith only [hi]⟩
    have ho := value_bound ht hM hs (show (lateLength i : ℝ) < 2 ^ 65 by linarith only [hi])
    linarith only [ho, mul_le_mul_of_nonneg_right hr (b_pos hM.base).le, hM.base]
  induction j with
  | zero => exact start 0 (Entry.reset_real.2.1.trans (by norm_num))
  | succ j ih =>
    rcases lt_or_ge (lateLength j : ℝ) (2 ^ 46) with hl | hl
    · exact start (j+1) ((late_bounds j).2.2.trans
        (mul_le_mul_of_nonneg_left hl.le (by norm_num)))
    have hlt : (lateLength j : ℝ) < lateLength (j + 1) := Nat.cast_lt.mpr (late_bounds j).2.1
    have hmid : Middle j := ⟨by linarith only [hl], hlt.trans hj⟩
    have hn : Middle (j+1) := ⟨hmid.1.trans hlt.le, hj⟩
    have hb := b_pos hM.base
    linarith only [fine_increment ht hM hs hl hmid hn, ih hmid.2,
      mul_le_mul_of_nonneg_left (root_lower j) hb.le, mul_pos hb (root_pos j)]

end CollatzLocal.Gate.Fine
end
