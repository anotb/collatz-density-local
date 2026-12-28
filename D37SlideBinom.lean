module
public import D37SlidePush

/-! Move to the skip selected by the row grid. The number of binary
positions skipped can depend on the primitive numerator. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide
open Finset CollatzPosDens
noncomputable section
set_option maxHeartbeats 1900000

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

variable {s l H : ℕ} {x : ResidueGroup s} {F : ℕ → ℕ → ℂ}

theorem Frame.skip (h : Frame x l H F) (r : ℕ) (hr : r < s) :
    ‖F 0 0‖ ≤ ∑ j ∈ range (r+1), (r.choose j:ℝ)/2^r * ‖F r j‖ := by
  have b (n : ℕ) (hn : n < s) :
      2^n * ‖F 0 0‖ ≤ ∑ j ∈ range (n+1), (n.choose j:ℝ) * ‖F n j‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,← pascal n (fun j => ‖F (n+1) j‖)]
      refine le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)) ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [mul_left_comm]
      have hj' := mem_range_succ_iff.mp hj
      exact mul_le_mul_of_nonneg_left (h.half n j (by omega)) (by positivity)
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact b r hr

#print axioms Frame.skip
end
end CollatzLocal.Narrow.Slide
end
