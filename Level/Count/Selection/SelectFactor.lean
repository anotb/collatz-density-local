module

public import Level.Count.Comparison.ErrorFourier
public import Level.Count.Comparison.ErrorTriangle
public import Level.Five.FiltersLowWord

/-!
# Full-space Fourier factorisation at a fixed binary count

Every count has a separate remaining law. The same constant multiplies
the full forecast and the head histogram, so the remaining transform
has no dependence on the normalisation of the prepared family.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {n D k a H i : ℕ} {A : Finset BWord}

theorem select_ft_scale (f : ResidueGroup D → ℝ) (c : ℝ) (ξ : ResidueGroup D) :
    lawFT (fun y => c * f y) ξ = (c : ℂ) * lawFT f ξ := by
  simp only [lawFT, fxDft, Complex.ofReal_mul, mul_assoc, ← mul_sum]
  ring

theorem select_ft_head (ha : a ≤ n) (H i : ℕ) (A : Finset BWord) (ξ : ResidueGroup a) :
    lawFT (headDensity n H A i) (3 ^ (n - a) * (ξ.val : ResidueGroup n)) =
      ((2 : ℂ) ^ H)⁻¹ * ∑ w ∈ A with ones w = i, fxChar a (-(headResidue a w * ξ)) := by
  simpa only [lawFT, residueReduction_self] using
    headDensity_fxDft_lift ha (le_refl n) H A i ξ

theorem select_ft_one (ha : a ≤ n) (hn : n ≤ D) (hi : i ≤ D)
    (hv : A ⊆ allWords H) (hc : ∀ w ∈ A, ones w = i) (c : ℝ)
    (T : ∀ d, ResidueGroup (D - d) → ℝ) (ξ : ResidueGroup a) :
    lawFT (fun y => c * headLaw D A T y) (3 ^ (D - a) * (ξ.val : ResidueGroup D)) =
      lawFT (fun y => c * headDensity n H A i y) (3 ^ (n - a) * (ξ.val : ResidueGroup n)) *
      afterHead D H T (3 ^ (D - a) * (ξ.val : ResidueGroup D)) i := by
  have hJ (w : BWord) (hw : w ∈ A) : ones w ∈ ({i} : Finset ℕ) :=
    mem_singleton.mpr (hc w hw)
  have hQ (j : ℕ) (hj : j ∈ ({i} : Finset ℕ)) : j ≤ D := (mem_singleton.mp hj).trans_le hi
  rw [select_ft_scale, select_ft_scale, headLaw_group hv hJ hQ T (ha.trans hn) ξ,
    sum_singleton, select_ft_head ha]
  simp only [mul_assoc]

noncomputable def selectGrouped (D : ℕ) (I : Finset ℕ) (V : ℕ → Finset BWord) (c : ℝ)
    (T : ∀ d, ResidueGroup (D - d) → ℝ) (x : ResidueGroup D) : ℝ :=
  ∑ j ∈ I, c * headLaw D (V j) T x

theorem select_grouped_amp (ha : a ≤ n) (hn : n ≤ D) (I : Finset ℕ)
    (V : ℕ → Finset BWord) (c : ℝ) (T : ∀ d, ResidueGroup (D - d) → ℝ)
    (z : ℕ → ℝ) (ξ : ResidueGroup a)
    (hI : ∀ j ∈ I, j ≤ D)
    (hV : ∀ j ∈ I, ∀ w ∈ V j, w.length = H ∧ ones w = j)
    (hT : ∀ j ∈ I, ‖afterHead D H T (3 ^ (D - a) * (ξ.val : ResidueGroup D)) j‖ ≤ z j) :
    errorAmp (selectGrouped D I V c T) (3 ^ (D - a) * (ξ.val : ResidueGroup D)) ≤
      ∑ j ∈ I, z j * errorAmp (fun y => c * headDensity n H (V j) j y)
        (3 ^ (n - a) * (ξ.val : ResidueGroup n)) := by
  change ‖lawFT (selectGrouped D I V c T) _‖ ≤ _
  unfold selectGrouped
  rw [lawFT_sum I (fun j x => c * headLaw D (V j) T x)]
  refine (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
  have hw : V j ⊆ allWords H := fun w h => mem_allWords.mpr (hV j hj w h).1
  rw [select_ft_one ha hn (hI j hj) hw (fun w h => (hV j hj w h).2), norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hT j hj) (norm_nonneg _)

theorem select_density_support (hk : k ≤ n) {r : ResidueGroup k}
    (hc : ∀ w ∈ A, headResidue k w = r) {y : ResidueGroup n} {c : ℝ}
    (hy : c * headDensity n H A i y ≠ 0) : residueReduction hk y = r := by
  by_contra h
  apply hy
  have he : ((A.filter fun w => ones w = i).filter fun w => headResidue n w = y) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨hwi,rfl⟩ := mem_filter.mp hw
    exact h ((residueReduction_headResidue hk w).trans (hc w (mem_filter.mp hwi).1))
  rw [headDensity, he, card_empty, Nat.cast_zero, mul_zero, mul_zero]

theorem select_grouped_support {I : Finset ℕ} {V : ℕ → Finset BWord}
    (hk : k ≤ D) {r : ResidueGroup k}
    (hc : ∀ j ∈ I, ∀ w ∈ V j, k ≤ ones w ∧ headResidue k w = r)
    (c : ℝ) (T : ∀ d, ResidueGroup (D - d) → ℝ) {y : ResidueGroup D}
    (hy : selectGrouped D I V c T y ≠ 0) : residueReduction hk y = r := by
  by_contra h
  apply hy
  refine sum_eq_zero fun j hj => ?_
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun w hw => ?_
  by_contra he
  obtain ⟨hl,hr⟩ := hc j hj w hw
  exact h ((bT_support_low hl hk he).trans hr)

end CollatzLocal.Narrow
end
