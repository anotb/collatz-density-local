module
public import D37SlideFrame

/-! Stop the row before a hard terminal date. Keep the number of
available time steps in every shift. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide.Cut
open Finset CollatzPosDens Five.Residual
noncomputable section
set_option maxHeartbeats 2600000

variable {s H : ℕ} {x : ResidueGroup s} {F : ℕ → ℕ → ℂ}

structure Live (x : ResidueGroup s) (H : ℕ) (F : ℕ → ℕ → ℂ) : Prop where
  step : ∀ t j, t < H → j < s+118 → 2 * F t j = F (t+1) j + turn x t j * F (t+1) (j+1)
  bound : ∀ t j, j ≤ s+118 → ‖F t j‖ ≤ 1

theorem Live.move (h : Live x H F) (r j : ℕ) (hj : j ≤ s) :
    Live (gridFreq x r j) (H-r) (fun t k => F (r+t) (j+k)) := by
  constructor
  · intro t k ht hk
    simpa only [Nat.add_assoc,turn_grid x r j hj t k] using
      h.step (r+t) (j+k) (by omega) (by omega)
  intro t k hk
  exact h.bound _ _ (by omega)

theorem Live.half (h : Live x H F) (t j : ℕ) (ht : t < H) (hj : j < s+118) :
    2 * ‖F t j‖ ≤ ‖F (t+1) j‖ + ‖F (t+1) (j+1)‖ := by
  have hh := norm_add_le (F (t+1) j) (turn x t j * F (t+1) (j+1))
  rwa [← h.step t j ht hj,norm_mul,Complex.norm_ofNat,norm_mul,
    turn,fxChar_norm_eq_one,one_mul] at hh

def pair (F a : ℕ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ j ∈ range (t+1), a t j * F t j

theorem Live.push_pair (h : Live x H F) (a : ℕ → ℕ → ℂ) (t : ℕ) (ht : t < s+118) (htm : t < H) :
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
  linear_combination -a t j / 2 * h.step t j htm ((mem_range_succ_iff.mp hj).trans_lt ht)

theorem Live.split_row (h : Live x H F) (a : ℕ → ℕ → ℂ)
    (ha : a 0 0 = 1) (n : ℕ) (hn : n ≤ s+118) (hmn : n ≤ H) :
    F 0 0 = pair F a n +
       ∑ t ∈ range n, ∑ j ∈ range (t+2), residual x a t j * F (t+1) j := by
  induction n with
  | zero => simp [pair, ha]
  | succ n ih =>
    rw [ih (by omega) (by omega), sum_range_succ]
    have ht : (∑ j ∈ range (n+2), residual x a n j * F (n+1) j) =
        pair F a n - pair F a (n+1) := by
      simp only [Five.Residual.residual, sub_mul, sum_sub_distrib, h.push_pair a n hn hmn]
      rfl
    rw [ht]
    ring

theorem Live.estimate (h : Live x H F)
    (a : ℕ → ℕ → ℂ) (ha : a 0 0 = 1) (n : ℕ) (hn : n ≤ s+118) (hmn : n ≤ H)
    {M : ℝ} (hm : 1 ≤ M) (hc : ∀ t j, j < s → ‖F t j‖ ≤ steepBound (s-j) * M) :
    ‖F 0 0‖ ≤ arcCost x a n (arcPrice steepBound 1.0625 s) * M := by
  have hle (v : ℂ) (t j : ℕ) (hj : j ≤ s+118) :
      ‖v * F t j‖ ≤ (‖v‖ * arcPrice steepBound 1.0625 s j) * M := by
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
    rw [arcPrice]
    split
    next hj' => exact hc t j hj'
    next => exact (h.bound t j hj).trans (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) hm)
  rw [h.split_row a ha n hn hmn, arcCost, add_mul]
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

private theorem pascal (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (n+1), (n.choose j:ℝ) * (f j + f (j+1))) =
    ∑ j ∈ range (n+2), ((n+1).choose j:ℝ) * f j := by
  have e : (∑ j ∈ range (n+1), (n.choose j:ℝ) * f j) =
      (∑ j ∈ range (n+1), (n.choose (j+1):ℝ) * f (j+1)) + f 0 := by
    have hh := sum_range_succ' (fun j => (n.choose j:ℝ)*f j) (n+1)
    rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : n < n+1),Nat.cast_zero,
      zero_mul,add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at hh
    exact hh
  simp only [mul_add,sum_add_distrib]
  rw [e,add_right_comm,← sum_add_distrib,sum_range_succ' (fun j => ((n+1).choose j:ℝ)*f j) (n+1)]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  refine congrArg (· + f 0) (sum_congr rfl fun j _ => ?_)
  rw [Nat.choose_succ_succ,Nat.cast_add,add_comm,add_mul]

theorem Live.skip (h : Live x H F) (r : ℕ) (hr : r < s) (ht : r ≤ H) :
    ‖F 0 0‖ ≤ ∑ j ∈ range (r+1), (r.choose j:ℝ)/2^r * ‖F r j‖ := by
  have b (n : ℕ) (hn : n < s) (hnH : n ≤ H) :
      2^n * ‖F 0 0‖ ≤ ∑ j ∈ range (n+1), (n.choose j:ℝ) * ‖F n j‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,← pascal n (fun j => ‖F (n+1) j‖)]
      refine le_trans (mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) (by norm_num)) ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [mul_left_comm]
      have hj' := mem_range_succ_iff.mp hj
      exact mul_le_mul_of_nonneg_left (h.half n j (by omega) (by omega)) (by positivity)
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact b r hr ht

#print axioms Live.estimate
#print axioms Live.skip
end
end CollatzLocal.Narrow.Slide.Cut
end
