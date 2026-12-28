module
public import D37SlideFrame

/-! A row certificate applies to any frame long enough to pair with it. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide
open Finset CollatzPosDens Five.Residual
noncomputable section
set_option maxHeartbeats 1800000

variable {s l H : ℕ} {x : ResidueGroup s} {F : ℕ → ℕ → ℂ}

def pair (F a : ℕ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ j ∈ range (t+1), a t j * F t j

theorem Frame.push_pair (h : Frame x l H F) (a : ℕ → ℕ → ℂ) (t : ℕ) (ht : t < s+l) :
    (∑ j ∈ range (t+2), push x a t j * F (t+1) j) = pair F a t := by
  let p := F (t+1)
  have h₀ : (∑ j ∈ range (t+2), (if j ≤ t then a t j / 2 else 0) * p j) =
      ∑ j ∈ range (t+1), a t j / 2 * p j := by
    rw [sum_range_succ, ite_eq_right (by omega : ¬t+1 ≤ t), zero_mul, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (mem_range_succ_iff.mp hj)]
  have h₁ : (∑ j ∈ range (t+2),
      (if j = 0 then 0 else a t (j-1) * turn x t (j-1) / 2) * p j) =
      ∑ j ∈ range (t+1), a t j * turn x t j / 2 * p (j+1) := by
    rw [sum_range_succ']
    simp
  simp only [push, add_mul, sum_add_distrib]
  rw [h₀, h₁, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  dsimp [p]
  linear_combination -a t j / 2 * h.step t j ((mem_range_succ_iff.mp hj).trans_lt ht)

theorem Frame.split_row (h : Frame x l H F) (a : ℕ → ℕ → ℂ)
    (ha : a 0 0 = 1) (n : ℕ) (hn : n ≤ s+l) :
    F 0 0 = pair F a n +
       ∑ t ∈ range n, ∑ j ∈ range (t+2), residual x a t j * F (t+1) j := by
  induction n with
  | zero => simp [pair, ha]
  | succ n ih =>
    rw [ih (by omega), sum_range_succ]
    have ht : (∑ j ∈ range (n+2), residual x a n j * F (n+1) j) =
        pair F a n - pair F a (n+1) := by
      simp only [Five.Residual.residual, sub_mul, sum_sub_distrib, h.push_pair a n hn]
      rfl
    rw [ht]
    ring

theorem Frame.estimate (h : Frame x l H F)
    (a : ℕ → ℕ → ℂ) (ha : a 0 0 = 1) (n : ℕ) (hn : n ≤ s+l)
    {M : ℝ} (hm : 1 ≤ M) (hc : ∀ t j, j < s → ‖F t j‖ ≤ steepBound (s-j) * M) :
    ‖F 0 0‖ ≤ arcCost x a n (arcPrice steepBound 1.0625 s) * M := by
  have hle (v : ℂ) (t j : ℕ) (hj : j ≤ s+l) :
      ‖v * F t j‖ ≤ (‖v‖ * arcPrice steepBound 1.0625 s j) * M := by
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
    rw [arcPrice]
    split
    next hj' => exact hc t j hj'
    next => exact (h.bound t j hj).trans (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) hm)
  rw [h.split_row a ha n hn, arcCost, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold pair
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun j hj => hle _ n j ((mem_range_succ_iff.mp hj).trans hn)
  · refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun t ht => (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun j hj => hle _ (t+1) j
      ((mem_range_succ_iff.mp hj).trans ((mem_range.mp ht).trans_le hn))

#print axioms Frame.split_row
#print axioms Frame.estimate
end
end CollatzLocal.Narrow.Slide
end
