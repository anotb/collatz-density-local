module

public import Level.Count.Arc.ArcBase

/-!
# Scalar checks for the sparse grid

The ratios and discounts are integers in thousandths. Clear the common
denominator before summing. The finite comparisons reduce in the kernel.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset

def gridNumerator (r q c : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => gridNumerator r q c j +
      r.choose j * (if (3 : ℕ)^j ≤ 2^r then c else 1000) * q^j * 1000^(r-j)

def gridCheck (r q c : ℕ) : Prop :=
  gridNumerator r q c (r+1) < 2^r * 1000^(r+1)

instance (r q c : ℕ) : Decidable (gridCheck r q c) := by unfold gridCheck; infer_instance

theorem grid_checks {r : ℕ} :
    (r ≤ 2 → gridCheck r 1075 902) ∧
    (r ≤ 8 → gridCheck r 1030 866) ∧
    (r ≤ 16 → gridCheck r 1030 756) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    interval_cases r <;> decide +kernel
  · intro hr
    interval_cases r <;> decide +kernel
  · intro hr
    interval_cases r <;> decide +kernel

theorem gridNumerator_eq (r q c k : ℕ) :
    gridNumerator r q c k = ∑ j ∈ range k,
      r.choose j * (if (3 : ℕ)^j ≤ 2^r then c else 1000) * q^j * 1000^(r-j) := by
  induction k with
  | zero => simp [gridNumerator]
  | succ k ih => rw [gridNumerator, ih, sum_range_succ]

noncomputable def gridScale (r : ℕ) (q c : ℝ) : ℝ :=
  ∑ j ∈ range (r+1), (r.choose j : ℝ) / 2^r *
    ((if (3 : ℕ)^j ≤ 2^r then c else 1) * q^j)

theorem gridCheck.lt {r q c : ℕ} (h : gridCheck r q c) :
    gridScale r (q / 1000) (c / 1000) < 1 := by
  have hp : (0 : ℝ) < 2^r * 1000^(r+1) := by positivity
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [one_mul, gridScale, sum_mul]
  have h' : (gridNumerator r q c (r+1) : ℝ) < 2^r * 1000^(r+1) := by
    exact_mod_cast (show gridNumerator r q c (r+1) < 2^r * 1000^(r+1) from h)
  refine lt_of_eq_of_lt ?_ h'
  rw [gridNumerator_eq, Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have he : (1000 : ℝ)^(r+1) = 1000^j * 1000^(r-j) * 1000 := by
    rw [← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.mp hj), pow_succ]
  rw [he, div_pow]
  split <;> push_cast <;> field_simp <;> ring

end CollatzLocal.Narrow
end
