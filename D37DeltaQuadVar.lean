module
public import D37DeltaQuadVarFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian variance of the admissible four-bit histograms. Dividing
out the common density leaves a geometric tilt and a multiplier ≥ 1
on exactly the two interior masses. The bound is uniform in the spacing. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
open Real Finset Gauss
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Polynomial (deficit)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem three {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : A*C ≤ B^2) : 0 ≤ deficit A B C 0 := by
  have h : 2*A*C ≤ B*(A+C) := by
    rcases le_total (2*B) (A+C) with e | e
    · linarith only [he,mul_le_mul_of_nonneg_left e hb]
    linarith only [sq_nonneg (A-C),mul_le_mul_of_nonneg_right e (add_nonneg ha hc)]
  unfold deficit
  linarith only [sq_nonneg (A-C),he,h,sq_nonneg (A+B+C)]

private theorem tilted {A B C D : ℕ} {r t : ℝ} (h : Shapes A B C D)
    (hr : 0 ≤ r) (ht : 1 ≤ t) :
    0 ≤ deficit A (B*r*t) (C*r^2*t) (D*r^3) := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  rcases h with ⟨ha,hs,⟨hd,he⟩|⟨hd,h₁,h₂,h₃,h₄,h₅⟩⟩
  · subst D
    rw [Nat.cast_zero,zero_mul]
    refine three (by positivity) (by positivity) (by positivity) ?_
    have e : (A:ℝ)*C ≤ (B:ℝ)^2 := by
      rcases he with e | e
      · rw [e,Nat.cast_zero,mul_zero]
        exact sq_nonneg _
      exact_mod_cast e
    have h₁ := mul_le_mul_of_nonneg_right e (show 0 ≤ r^2*t by positivity)
    have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ (B:ℝ)^2*r^2*t by positivity)
    linarith only [h₁,h₂]
  have e : Polynomial.Four A B C D := ⟨hs,ha,hd,h₁,h₂,h₃,h₄,h₅⟩
  simpa only [one_pow,mul_one] using Polynomial.four e zero_le_one hr ht

variable {U : Fin 16 → ℕ}

private theorem strata (h : ∀ i, U i ≤ 3) (f : ℕ → ℝ) :
    (∑ i, f (U i)) = pop U 0*f 0 + pop U 1*f 1 + pop U 2*f 2 + pop U 3*f 3 := by
  have e (k : ℕ) : (∑ i with U i = k, f (U i)) = pop U k * f k := by
    rw [show (∑ i with U i = k, f (U i)) = ∑ _i with U _i = k, f k from
      sum_congr rfl (fun i hi => congrArg f (mem_filter.mp hi).2),
      sum_const,nsmul_eq_mul]
    rfl
  rw [← sum_fiberwise_of_maps_to (t:=range 4) (g:=U) (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (h i)))]
  simp only [e, sum_range_succ, sum_range_zero, zero_add]


private def weight (U : Fin 16 → ℕ) (x a b : ℝ) (k : ℕ) :=
  (pop U k:ℝ)*pdf (x + (b+k*a))

private theorem gaussian (h : Histogram U) (x a b : ℝ) :
    0 ≤ deficit (weight U x a b 0) (weight U x a b 1)
      (weight U x a b 2) (weight U x a b 3) := by
  let z := x+b
  let r := exp (-a*z - 3*a^2/2)
  let t := exp (a^2)
  have ht : 1 ≤ t := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hr : 0 ≤ r := (exp_pos _).le
  have e₀ : weight U x a b 0 = (pop U 0 : ℝ) * pdf z := by simp [weight,z]
  have e₁ : weight U x a b 1 = pop U 1*r*t * pdf z := by
    simp only [weight,Nat.cast_one,one_mul,← add_assoc x b]
    change (pop U 1 : ℝ) * pdf (z+a) = _
    rw [pdf_shift,show -a*z-a^2/2=(-a*z - 3*a^2/2)+a^2 by ring,exp_add]
    unfold r t
    ring
  have e₂ : weight U x a b 2 = pop U 2*r^2*t * pdf z := by
    simp only [weight,Nat.cast_ofNat,← add_assoc x b]
    change (pop U 2 : ℝ) * pdf (z+2*a) = _
    rw [pdf_shift,show -(2*a)*z-(2*a)^2/2=(↑(2:ℕ):ℝ)*(-a*z - 3*a^2/2)+a^2 by
      norm_num;ring,exp_add,Real.exp_nat_mul]
    unfold r t
    ring
  have e₃ : weight U x a b 3 = pop U 3*r^3 * pdf z := by
    simp only [weight,Nat.cast_ofNat,← add_assoc x b]
    change (pop U 3 : ℝ) * pdf (z+3*a) = _
    rw [pdf_shift,show -(3*a)*z-(3*a)^2/2=(↑(3:ℕ):ℝ)*(-a*z - 3*a^2/2) by
      norm_num;ring,Real.exp_nat_mul]
    unfold r
    ring
  rw [e₀,e₁,e₂,e₃]
  exact (mul_nonneg (tilted h.2 hr ht) (sq_nonneg (pdf z))).trans_eq
    (by unfold deficit; ring)


private theorem collect (h : Histogram U) (x a b : ℝ) (f : ℝ → ℝ) :
    (∑ i, f (b+U i*a) * pdf (x+(b+U i*a))) =
      f b * weight U x a b 0 + f (b+a) * weight U x a b 1 +
      f (b+2*a) * weight U x a b 2 + f (b+3*a) * weight U x a b 3 := by
  have e := strata h.1 (fun k => f (b+k*a) * pdf (x+(b+k*a)))
  refine e.trans ?_
  simp only [weight,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,one_mul,add_zero]
  ring

private theorem variance_real {A B C D a b s : ℝ}
    (h : 0 ≤ deficit A B C D) (hv : s^2 ≤ 1 - (68075/100000)*a^2) :
    (b^2*A+(b+a)^2*B+(b+2*a)^2*C+(b+3*a)^2*D)*(A+B+C+D) -
      (b*A+(b+a)*B+(b+2*a)*C+(b+3*a)*D)^2 ≤
      (1-s^2)*(A+B+C+D)^2 := by
  have he : (b^2*A+(b+a)^2*B+(b+2*a)^2*C+(b+3*a)^2*D)*(A+B+C+D) -
      (b*A+(b+a)*B+(b+2*a)*C+(b+3*a)*D)^2 =
      (68075/100000)*a^2*(A+B+C+D)^2 - a^2*deficit A B C D/4000 := by
    unfold deficit
    ring
  rw [he]
  refine le_trans (sub_le_self _ (by positivity)) ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hv]) (sq_nonneg _)

theorem variance_tight (h : Histogram U) {a s : ℝ} (_ha : 0 < a) (_hs : 0 < s)
    (hv : s^2 ≤ 1-(68075/100000)*a^2) (b : ℝ) :
    Gauss.VarianceBound univ (fun i => b + U i*a) s := by

  intro x
  have hm := collect h x a b (fun _ => 1)
  simp only [one_mul] at hm
  have hs₁ := collect h x a b (fun y => y)
  have hs₂ := collect h x a b (fun y => y^2)
  unfold second first mass
  rw [hm,hs₁,hs₂]
  exact variance_real (gaussian h x a b) hv

theorem variance (h : Histogram U) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hv : s^2 ≤ 1-0.69*a^2) (b : ℝ) :
    Gauss.VarianceBound univ (fun i => b + U i*a) s :=
  variance_tight h ha hs (by linarith only [hv,sq_nonneg a]) b

#print axioms variance_tight
#print axioms variance
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
end
end



