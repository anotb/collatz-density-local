module

public import Level.Five.KrawPhaseWord
public import Level.Five.VisitTailFair
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Endpoint charges from finite binary counts

Let D be the number of ones in n independent bits. The two tails of the
h-th waiting time sum to twice the expected positive parts of h-D and D-h.
This follows by exposing a single extra bit. In particular summing over
all parent clock values costs a single charge at each endpoint, without
multiplication by the number of parent times.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five

noncomputable def shortfall (h n : ℕ) : ℝ :=
  ∑ w ∈ allWords n, ((2 : ℝ) ^ w.length)⁻¹ * 2 * ((h - ones w : ℕ) : ℝ)

noncomputable def surplus (h n : ℕ) : ℝ :=
  ∑ w ∈ allWords n, ((2 : ℝ) ^ w.length)⁻¹ * 2 * ((ones w - h : ℕ) : ℝ)

noncomputable def lateFee (h n : ℕ) : ℝ :=
  bmass ((allWords n).filter (fun w => ones w < h))

noncomputable def earlyFee (h n : ℕ) : ℝ :=
  bmass ((allWords n).filter (fun w => h ≤ ones w))

theorem shortfall_step (h n : ℕ) : shortfall h n - shortfall h (n+1) = lateFee h n := by
  rw [shortfall, shortfall, Kraw.sum_words_cons, ← sum_add_distrib, ← sum_sub_distrib,
    lateFee, bmass, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  have ht : ones (true :: w) = ones w + 1 := by simp [ones]
  have hf : ones (false :: w) = ones w := by simp [ones]
  rw [ht, hf, List.length_cons, List.length_cons, pow_succ, mul_inv]
  split
  · rename_i hw
    rw [show h - ones w = h - (ones w + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  · rename_i hw
    rw [Nat.sub_eq_zero_of_le (by omega : h ≤ ones w),
      Nat.sub_eq_zero_of_le (by omega : h ≤ ones w + 1)]
    simp

theorem surplus_step (h n : ℕ) : surplus h (n+1) - surplus h n = earlyFee h n := by
  rw [surplus, surplus, Kraw.sum_words_cons, ← sum_add_distrib, ← sum_sub_distrib,
    earlyFee, bmass, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  have ht : ones (true :: w) = ones w + 1 := by simp [ones]
  have hf : ones (false :: w) = ones w := by simp [ones]
  rw [ht, hf, List.length_cons, List.length_cons, pow_succ, mul_inv]
  split
  · rename_i hw
    rw [show ones w + 1 - h = ones w - h + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  · rename_i hw
    rw [Nat.sub_eq_zero_of_le (by omega : ones w ≤ h),
      Nat.sub_eq_zero_of_le (by omega : ones w + 1 ≤ h)]
    simp

theorem shortfall_formula (h n : ℕ) :
    shortfall h n = 2 / (2 : ℝ) ^ n *
      ∑ i ∈ range (n+1), (n.choose i : ℝ) * ((h-i : ℕ) : ℝ) := by
  rw [← Kraw.sum_words_count n (fun i => ((h-i : ℕ) : ℝ)), mul_sum, shortfall]
  exact sum_congr rfl fun w hw => by rw [mem_allWords.mp hw, div_eq_mul_inv]; ring

theorem surplus_formula (h n : ℕ) :
    surplus h n = 2 / (2 : ℝ) ^ n *
      ∑ i ∈ range (n+1), (n.choose i : ℝ) * ((i-h : ℕ) : ℝ) := by
  rw [← Kraw.sum_words_count n (fun i => ((i-h : ℕ) : ℝ)), mul_sum, surplus]
  exact sum_congr rfl fun w hw => by rw [mem_allWords.mp hw, div_eq_mul_inv]; ring

variable {a b h L U : ℕ}

theorem window_excess (hh : 0 < h) (hab : a ≤ b) (hb : b ≤ U) (L : ℕ) :
    (∑ S ∈ Icc a b, (lateFee h (U-S) + earlyFee h (L-S-1))) ≤
      shortfall h (U-b) + surplus h (L-a) := by
  let g (S : ℕ) := shortfall h (U+1-S) - surplus h (L-S)
  have he (S : ℕ) (hs : S ∈ Icc a b) :
      lateFee h (U-S) + earlyFee h (L-S-1) = g (S+1) - g S := by
    have hsu := (mem_Icc.mp hs).2.trans hb
    have hl : surplus h (L-S) - surplus h (L-(S+1)) = earlyFee h (L-S-1) := by
      by_cases hS : S < L
      · rw [show L-S = L-(S+1)+1 by omega, surplus_step,
          show L-(S+1) = L-S-1 by omega, Nat.add_sub_cancel]
      · have hz : earlyFee h 0 = 0 := by
          have ht : ¬h ≤ 0 := by omega
          simp [earlyFee, bmass, allWords, sum_filter, ht]
        rw [show L-S = 0 by omega, show L-(S+1) = 0 by omega, sub_self, Nat.zero_sub, hz]
    unfold g
    rw [Nat.add_sub_add_right, show U+1-S = U-S+1 by omega,
      ← shortfall_step, ← hl]
    ring
  rw [sum_congr rfl he, sum_Icc_sub hab g]
  unfold g
  rw [Nat.add_sub_add_right]
  have hp (i : ℕ) : 0 ≤ shortfall h i := by unfold shortfall; positivity
  have hs (i : ℕ) : 0 ≤ surplus h i := by unfold surplus; positivity
  linarith only [hp (U+1-a), hs (L-(b+1))]

end CollatzLocal.Narrow
end
