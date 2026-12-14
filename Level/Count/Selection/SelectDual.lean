module

public import Level.Five.Filters

/-!
# Incorporating a clock-mass constraint into the countwise norm estimate

Upper rounding of the amplitude and lower rounding of the penalty
both enlarge the price. A zero count cap or a zero multiplier requires
no exceptional convention in the price formula.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens Five

noncomputable def headDual (a c : ℝ) : ℝ :=
  if 2 * c ≤ a then a - c else a ^ 2 / (4 * c)

theorem headDual_upper {a c y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hy : y ≤ 1) :
    a * y - c * y ^ 2 ≤ headDual a c := by
  unfold headDual
  split
  · rename_i h
    have h1 : 0 ≤ a - c * (1 + y) := by
      linarith only [h, mul_le_mul_of_nonneg_left hy hc]
    linarith only [mul_nonneg (sub_nonneg.mpr hy) h1]
  · rename_i h
    have hp : 0 < 4 * c := by linarith only [ha, not_le.mp h]
    rw [le_div_iff₀ hp]
    linarith only [sq_nonneg (a - 2 * c * y)]

private theorem ratio_square {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hxb : x ≤ b) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ x = b * y ^ 2 := by
  rcases hb.eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by rw [← h, zero_mul]; exact hx.antisymm' (hxb.trans_eq h.symm)⟩
  refine ⟨√(x / b), Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one h).mpr hxb), ?_⟩
  rw [Real.sq_sqrt (div_nonneg hx hb), mul_div_cancel₀ _ h.ne']

/-- Here c is already multiplied by λ. This accommodates two stages of
downward rounding in a finite integer calculation. -/
theorem headDual_count {z x b p a c L : ℝ}
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hb : 0 ≤ b) (hxb : x ≤ 0.751 * b)
    (ha : 0.751 * z * √b ≤ a) (hc : 0 ≤ c) (hpc : c ≤ L * (0.751 * p * b)) :
    z * √(0.751 * x) ≤ L * (p * x) + headDual a c := by
  obtain ⟨y, hy, hy', he⟩ := ratio_square hx (by positivity) hxb
  have he' : √(0.751 * x) ≤ 0.751 * √b * y := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [he, mul_pow, mul_pow, Real.sq_sqrt hb]
    exact le_of_eq (by ring)
  have hyz : z * √(0.751 * x) ≤ a * y := by
    refine (mul_le_mul_of_nonneg_left he' hz).trans ?_
    rw [show z * (0.751 * √b * y) = 0.751 * z * √b * y by ring]
    exact mul_le_mul_of_nonneg_right ha hy
  have hyp : c * y ^ 2 ≤ L * (p * x) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_right hpc (sq_nonneg y)).trans_eq (by ring)
  linarith only [hyz, hyp, headDual_upper ((show 0 ≤ 0.751 * z * √b by positivity).trans ha) hc hy']

variable {ι : Type*}

structure HeadDualData (I : Finset ι) (z x b p a c : ι → ℝ) (L : ℝ) : Prop where
  multiplier : 0 ≤ L
  amplitude : ∀ i ∈ I, 0 ≤ z i
  mass : ∀ i ∈ I, 0 ≤ x i
  tail : ∀ i ∈ I, 0 ≤ b i
  bound : ∀ i ∈ I, x i ≤ 0.751 * b i
  clock : (∑ i ∈ I, p i * x i) ≤ 8.2
  rounded : ∀ i ∈ I, 0.751 * z i * √(b i) ≤ a i
  penalty : ∀ i ∈ I, 0 ≤ c i ∧ c i ≤ L * (0.751 * p i * b i)

theorem HeadDualData.upper {I : Finset ι} {z x b p a c : ι → ℝ} {L : ℝ}
    (h : HeadDualData I z x b p a c L) :
    (∑ i ∈ I, z i * √(0.751 * x i)) ≤ L * 8.2 + ∑ i ∈ I, headDual (a i) (c i) := by
  have hs := sum_le_sum (s := I) fun i hi => headDual_count (h.amplitude i hi)
    (h.mass i hi) (h.tail i hi) (h.bound i hi) (h.rounded i hi)
    (h.penalty i hi).1 (h.penalty i hi).2
  rw [sum_add_distrib, ← mul_sum] at hs
  exact hs.trans (add_le_add_left (mul_le_mul_of_nonneg_left h.clock h.multiplier) _)

theorem HeadDualData.square {I : Finset ι} {z x b p a c : ι → ℝ} {L B : ℝ}
    (h : HeadDualData I z x b p a c L)
    (hb : L * 8.2 + ∑ i ∈ I, headDual (a i) (c i) ≤ B)
    {m n D : ℕ} {F : ResidueGroup D → ℝ}
    (ht : residueAvg D (fun y => detail m n F y ^ 2) ≤
      (∑ i ∈ I, z i * √(0.751 * x i)) ^ 2) :
    residueAvg D (fun y => detail m n F y ^ 2) ≤ B ^ 2 :=
  ht.trans (pow_le_pow_left₀ (sum_nonneg fun i hi =>
    mul_nonneg (h.amplitude i hi) (Real.sqrt_nonneg _)) (h.upper.trans hb) _)

end CollatzLocal.Narrow
end
