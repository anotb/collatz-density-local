module

public import Level.Five.HeadLift

/-!
# The triangle inequality over retained counts

After lifting each head histogram to the ambient precision one may
sum its Fourier norm against the norm of the final detail. This realizes
Minkowski without passing between the normalized and Euclidean norms.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five

variable {ι κ : Type*}

/-- A finite nonnegative matrix estimate. Each column can use a separate
upper bound for its squared Euclidean norm. -/
theorem error_matrix (U : Finset κ) (I : Finset ι) (a : κ → ℝ) (b : ι → κ → ℝ)
    (z X : ι → ℝ) (ha : ∀ w ∈ U, 0 ≤ a w) (hz : ∀ i ∈ I, 0 ≤ z i)
    (h : ∀ w ∈ U, a w ≤ ∑ i ∈ I, z i * b i w)
    (hx : ∀ i ∈ I, (∑ w ∈ U, b i w ^ 2) ≤ X i) :
    (∑ w ∈ U, a w ^ 2) ≤ (∑ i ∈ I, z i * √(X i)) ^ 2 := by
  let A := ∑ w ∈ U, a w ^ 2
  have hp : 0 ≤ A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hp' : 0 ≤ ∑ i ∈ I, z i * √(X i) :=
    sum_nonneg (fun i hi => mul_nonneg (hz i hi) (Real.sqrt_nonneg _))
  have hc (i : ι) (hi : i ∈ I) : (∑ w ∈ U, a w * b i w) ≤ √A * √(X i) := by
    have hxi : 0 ≤ X i := (sum_nonneg fun w _ => sq_nonneg (b i w)).trans (hx i hi)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hxi]
    exact (sum_mul_sq_le_sq_mul_sq U a (b i)).trans (mul_le_mul_of_nonneg_left (hx i hi) hp)
  have hb : A ≤ √A * (∑ i ∈ I, z i * √(X i)) := by
    calc
      A ≤ ∑ w ∈ U, a w * (∑ i ∈ I, z i * b i w) :=
        sum_le_sum fun w hw => by rw [sq]; exact mul_le_mul_of_nonneg_left (h w hw) (ha w hw)
      _ = ∑ i ∈ I, z i * (∑ w ∈ U, a w * b i w) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        rw [mul_left_comm (√A)]
        exact mul_le_mul_of_nonneg_left (hc i hi) (hz i hi)
  change A ≤ _
  by_cases hA : A = 0
  · rw [hA]
    exact sq_nonneg _
  have hA' : 0 < √A := Real.sqrt_pos.mpr (lt_of_le_of_ne hp (Ne.symm hA))
  have hle := (mul_le_mul_iff_right₀ hA').mp ((Real.mul_self_sqrt hp).trans_le hb)
  exact (Real.sq_sqrt hp).symm.trans_le (pow_le_pow_left₀ hA'.le hle _)

variable {D m n : ℕ}

noncomputable def errorAmp (F : ResidueGroup D → ℝ) (ω : ResidueGroup D) : ℝ :=
  ‖((3 : ℂ) ^ D)⁻¹ * fxDft D (fun y => (F y : ℂ)) ω‖

theorem error_triangle (hmn : m ≤ n) (hn : n ≤ D) (F : ResidueGroup D → ℝ)
    (I : Finset ι) (G : ι → ResidueGroup n → ℝ) (z X : ι → ℝ)
    (hz : ∀ i ∈ I, 0 ≤ z i)
    (hx : ∀ i ∈ I, residueAvg n (fun x => G i x ^ 2) ≤ X i)
    (hF : ∀ a, m < a → a ≤ n → ∀ ξ : ResidueGroup a, IsUnit ξ →
      errorAmp F (3 ^ (D-a) * (ξ.val : ResidueGroup D)) ≤
      ∑ i ∈ I, z i * errorAmp (G i) (3 ^ (n-a) * (ξ.val : ResidueGroup n))) :
    residueAvg D (fun x => detail m n F x ^ 2) ≤ (∑ i ∈ I, z i * √(X i)) ^ 2 := by
  let g (i : ι) (y : ResidueGroup D) := G i (residueReduction hn y)
  have he {a : ℕ} (han : a ≤ n) (ξ : ResidueGroup a) (i : ι) :
      errorAmp (g i) (3 ^ (D-a) * (ξ.val : ResidueGroup D)) =
      errorAmp (G i) (3 ^ (n-a) * (ξ.val : ResidueGroup n)) := by
    have h := fxDft_lift_pair han (le_refl n) (fun y => (G i y : ℂ)) ξ
    have hr (x : ResidueGroup n) : residueReduction (le_refl n) x = x := by
      rw [← ZMod.natCast_zmod_val x, residueReduction_natCast]
    simp only [hr] at h
    rw [errorAmp, errorAmp, fxDft_lift_pair han hn (fun y => (G i y : ℂ)) ξ, h]
  rw [← normalized_fxDft_energy]
  refine error_matrix univ I (errorAmp (detail m n F)) (fun i => errorAmp (g i))
    z X (fun _ _ => norm_nonneg _) hz ?_ ?_
  · intro ω _
    unfold errorAmp
    rw [fxDft_detail hmn hn F ω]
    split
    · next h =>
      obtain ⟨a, hma, han, ξ, hξ, rfl⟩ := detail_frequency hmn hn h.1 h.2
      have hc := hF a hma han ξ hξ
      simp only [← he han ξ] at hc
      exact hc
    · rw [mul_zero, norm_zero]
      exact sum_nonneg fun i hi => mul_nonneg (hz i hi) (norm_nonneg _)
  · intro i hi
    unfold errorAmp
    rw [normalized_fxDft_energy]
    exact (residueAvg_comp_residueReduction hn (fun y => G i y ^ 2)).trans_le (hx i hi)

end CollatzLocal.Narrow
end
