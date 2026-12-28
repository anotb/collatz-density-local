module

public import NearBand
import all Level.Five.GateNarrowErrorBase

/-!
# Cauchy over times with unequal energies

Use one copy of each energy in the first quadratic sum and the
corresponding histogram mass in the second. The total energy now
replaces the product of the number of clocks and a worst case.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock.Near

open Finset CollatzPosDens Five

variable {q m : ℕ} {b : ℝ} {E : ℕ → ℝ}
variable {W : Finset ℕ} {A' f' : ℕ → ResidueGroup q → ℝ} {B M M' e r δ : ℝ}


theorem error_sum (hm : m ≤ q) (ha : ∀ i ∈ W, ∀ x, 0 ≤ A' i x ∧ A' i x ≤ 0.376)
    (hc : ∀ i ∈ W, BandBound m q (f' i) (E i) (2 * b))
    (hB : B = ∑ i ∈ W, residueAvg q (A' i))
    (hM : M = ∑ i ∈ W, residueAvg q (fun x => A' i x * proj m (f' i) x))
    (hM' : M' = (∑ i ∈ W, residueAvg q (fun x => A' i x * f' i x)) - δ)
    (he : √(0.376 * ∑ i ∈ W, E i) ≤ e) (hr : 0.376 * W.card * b + |δ| ≤ r) :
    |M' - M| ≤ e * √B + r := by
  have hs : (∑ i ∈ W, √(0.376 * E i) * √(residueAvg q (A' i))) ≤
      √(0.376 * ∑ i ∈ W, E i) * √B := by
    have hp (i : ℕ) (hi : i ∈ W) : 0 ≤ residueAvg q (A' i) :=
      avg_pos (fun x => (ha i hi x).1)
    have hE (i : ℕ) (hi : i ∈ W) : 0 ≤ E i := by
      obtain ⟨g,_,_,h,_⟩ := hc i hi
      exact (avg_pos (a := fun x => g x ^ 2) fun x => sq_nonneg _).trans h
    have hp' : 0 ≤ B := hB.symm ▸ sum_nonneg hp
    have hE' : 0 ≤ ∑ i ∈ W, E i := sum_nonneg hE
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp']
    refine (sum_mul_sq_le_sq_mul_sq W (fun i => √(0.376 * E i))
      (fun i => √(residueAvg q (A' i)))).trans_eq ?_
    rw [hB,mul_sum W E (0.376 : ℝ)]
    exact congrArg₂ (· * ·) (sum_congr rfl fun i hi =>
      Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.376) (hE i hi))) (sum_congr rfl fun i hi =>
      Real.sq_sqrt (hp i hi))
  rw [hM', hM, sub_right_comm, ← sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add_left
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => error_slice hm (ha i hi) (hc i hi)))
    _).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_assoc]
  refine add_le_add ?_ (le_trans (le_of_eq (by ring)) hr)
  exact hs.trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))

#print axioms error_sum

end CollatzLocal.Narrow.Fourth.JointClock.Near
end
