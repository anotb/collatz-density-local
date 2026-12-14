module

public import Level.Five.BandBound

/-!
# Parent histograms in the geometric forecast

A time slice has density in [0, .376]. The discarded part of a band
has zero mean, so centering the test at .188 gives the half-norm price.
On the retained part use the second moment of each histogram and then
Cauchy across the allowed parent times.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five

variable {q m : ℕ} {A f g : ResidueGroup q → ℝ} {E b : ℝ}

private theorem avg_pos {a : ResidueGroup q → ℝ} (ha : ∀ x, 0 ≤ a x) :
    0 ≤ residueAvg q a := by
  rw [residueAvg_def]
  exact mul_nonneg (by positivity) (sum_nonneg fun x _ => ha x)

private theorem pair_energy (A g : ResidueGroup q → ℝ) :
    residueAvg q (fun x => A x * g x) ^ 2 ≤
      residueAvg q (fun x => A x ^ 2) * residueAvg q (fun x => g x ^ 2) := by
  rw [residueAvg_def, residueAvg_def, residueAvg_def, mul_pow, sq ((3 : ℝ) ^ q)⁻¹,
    mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ A g) (by positivity)

private theorem pair_retained (ha : ∀ x, 0 ≤ A x ∧ A x ≤ 0.376)
    (he : residueAvg q (fun x => g x ^ 2) ≤ E) :
    |residueAvg q (fun x => A x * g x)| ≤ √(0.376 * E) * √(residueAvg q A) := by
  have ha' : 0 ≤ residueAvg q A := avg_pos (fun x => (ha x).1)
  have hg := avg_pos (a := fun x => g x ^ 2) (fun x => sq_nonneg _)
  have h₂ : residueAvg q (fun x => A x ^ 2) ≤ 0.376 * residueAvg q A := by
    refine (residueAvg_mono (g := fun x => 0.376 * A x) ?_).trans_eq ?_
    · intro x
      rw [sq]
      exact mul_le_mul_of_nonneg_right (ha x).2 (ha x).1
    · rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (hg.trans he)), Real.sq_sqrt ha']
  exact (pair_energy A g).trans ((mul_le_mul h₂ he hg (by positivity)).trans_eq (by ring))

private theorem pair_discarded (ha : ∀ x, 0 ≤ A x ∧ A x ≤ 0.376)
    (hzero : proj m g = 0) (hb : residueAvg q (fun x => |g x|) ≤ 2 * b) :
    |residueAvg q (fun x => A x * g x)| ≤ 0.376 * b := by
  have hz := orthogonal_of_proj (proj_const (D := q) m 0.188) hzero
  have he : residueAvg q (fun x => A x * g x) =
      residueAvg q (fun x => (A x - 0.188) * g x) := by
    simp only [sub_mul, residueAvg_sub, hz, sub_zero]
  rw [he]
  calc
    _ ≤ 0.188 * residueAvg q (fun x => |g x|) := by
      rw [residueAvg_def, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((3 : ℝ) ^ q)⁻¹),
        residueAvg_def, mul_left_comm (0.188 : ℝ), mul_sum univ _ (0.188 : ℝ)]
      refine mul_le_mul_of_nonneg_left
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)) (by positivity)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
      · linarith only [(ha x).1]
      · linarith only [(ha x).2]
    _ ≤ 0.376 * b := by linarith only [hb]

theorem error_slice (hm : m ≤ q) (ha : ∀ x, 0 ≤ A x ∧ A x ≤ 0.376)
    (hc : BandBound m q f E (2 * b)) :
    |residueAvg q (fun x => A x * f x) - residueAvg q (fun x => A x * proj m f x)| ≤
      √(0.376 * E) * √(residueAvg q A) + 0.376 * b := by
  obtain ⟨g, _, hzero, he, hb⟩ := hc
  have hd : proj m (fun x => detail m q f x - g x) = 0 := by
    rw [proj_sub, proj_detail_zero le_rfl hm, hzero]
    ext
    simp
  have h := (abs_add_le _ _).trans
    (add_le_add (pair_retained ha he) (pair_discarded ha hd hb))
  simp only [detail, proj_eq_of_le (le_refl q), mul_sub, residueAvg_sub, add_sub_cancel] at h
  exact h

variable {W : Finset ℕ} {A' f' : ℕ → ResidueGroup q → ℝ} {B M M' e r δ : ℝ}

/-- A shared discarded probability and a shared energy bound suffice,
even though the event defining the future law can depend on the time. -/
theorem error_step (hm : m ≤ q) (ha : ∀ i ∈ W, ∀ x, 0 ≤ A' i x ∧ A' i x ≤ 0.376)
    (hc : ∀ i ∈ W, BandBound m q (f' i) E (2 * b))
    (hB : B = ∑ i ∈ W, residueAvg q (A' i))
    (hM : M = ∑ i ∈ W, residueAvg q (fun x => A' i x * proj m (f' i) x))
    (hM' : M' = (∑ i ∈ W, residueAvg q (fun x => A' i x * f' i x)) - δ)
    (he : √(0.376 * W.card * E) ≤ e) (hr : 0.376 * W.card * b + |δ| ≤ r) :
    |M' - M| ≤ e * √B + r := by
  have hs : (∑ i ∈ W, √(residueAvg q (A' i))) ≤ √(W.card : ℝ) * √B := by
    have hp (i : ℕ) (hi : i ∈ W) : 0 ≤ residueAvg q (A' i) :=
      avg_pos (fun x => (ha i hi x).1)
    have hp' : 0 ≤ B := hB.symm ▸ sum_nonneg hp
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hp']
    have h := sum_mul_sq_le_sq_mul_sq W (fun _ => (1 : ℝ))
      (fun i => √(residueAvg q (A' i)))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    refine h.trans_eq (congrArg ((W.card : ℝ) * ·) ?_)
    rw [hB]
    exact sum_congr rfl fun i hi => Real.sq_sqrt (hp i hi)
  rw [hM', hM, sub_right_comm, ← sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add_left
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => error_slice hm (ha i hi) (hc i hi)))
    _).trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, add_assoc]
  refine add_le_add ?_ (le_trans (le_of_eq (by ring)) hr)
  refine (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans ?_
  rw [← mul_assoc, ← Real.sqrt_mul' _ (Nat.cast_nonneg _), mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)

end CollatzLocal.Narrow
end
