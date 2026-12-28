module
public import D37NoiseMarker

/-! The eight windows split exactly at the first binary digit.
The phase is retained in the true branch. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

variable {k : Fin 8} {H i Q : ℕ}

theorem split_ends (h : H < (Calendar.first k).date) (i : ℕ) :
    endings H i k =
      (endings (H+1) i k).image (List.cons false) ∪
      (endings (H+1) (i+1) k).image (List.cons true) := by
  ext w
  cases w with
  | nil => simp [endings,mem_allWords]; omega
  | cons b w =>
    simp only [endings,mem_union,mem_image,mem_filter,mem_allWords]
    cases b <;> simp [ones] <;> omega

def pieceEnd (H i : ℕ) (k : Fin 8) (Q : ℕ) (x : ResidueGroup Q) : ℂ :=
  lawFT (refHead Q (endings H i k)) x

theorem end_bound (H i : ℕ) (k : Fin 8) (h : 1560 ≤ i+Q) (x : ResidueGroup Q) :
    ‖pieceEnd H i k Q x‖ ≤ 1 := by
  refine le_trans (amp_le_mean (f:=refHead Q (endings H i k)) ?_ _) ?_
  · intro y
    unfold refHead headLaw
    exact sum_nonneg fun _ _ => bT_nonneg (fun _ => refDensity_nonneg _ _) _
  have ho : ∀ v ∈ endings H i k, ones v ≤ Q := fun _ hv =>
    (ends_bound hv).trans (by omega)
  have hf : BPrefixFree (endings H i k) := bPrefixFree_of_length
    (n:=(Calendar.first k).date-H) (fun _ hv => mem_allWords.mp (mem_filter.mp hv).1)
  exact (residueAvg_sum_bT_refDensity _ ho).le.trans (bmass_le_one hf)

private theorem combine (h : H < (Calendar.first k).date) (hQ : 0 < Q) (hq : 1560 ≤ i+Q) :
    refHead Q (endings H i k) =
      fun y => bT Q Q [false] (refHead Q (endings (H+1) i k)) y +
        bT Q (Q-1) [true] (refHead (Q-1) (endings (H+1) (i+1) k)) y := by
  have hd : Disjoint ((endings (H+1) i k).image (List.cons false))
      ((endings (H+1) (i+1) k).image (List.cons true)) := by
    refine disjoint_left.mpr fun w hu hv => ?_
    obtain ⟨_,_,rfl⟩ := mem_image.mp hu
    obtain ⟨_,_,hh⟩ := mem_image.mp hv
    cases hh
  have inj (b : Bool) : Function.Injective (List.cons b) := by
    intro x y hxy
    exact (List.cons.inj hxy).2
  funext y
  rw [split_ends h,refHead,headLaw,sum_union hd,
    sum_image (inj false).injOn,sum_image (inj true).injOn]
  refine congrArg₂ (·+·) ?_ ?_
  · exact concat_law [false] (by simp [ones]) (endings (H+1) i k) (fun v hv => by
      have hh := ends_bound hv
      simp only [show ones [false] = 0 by rfl]
      omega) y
  exact concat_law [true] (by simpa [ones] using (show 1 ≤ Q from hQ)) (endings (H+1) (i+1) k) (fun v hv => by
    have hh := (mem_filter.mp hv).2.2.trans (Calendar.first_bound k).1.le
    simp only [show ones [true] = 1 by rfl]
    omega) y

theorem end_step (h : H < (Calendar.first k).date) (hQ : 0 < Q) (hq : 1560 ≤ i+Q)
    (x : ResidueGroup Q) :
    2 * pieceEnd H i k Q x =
      pieceEnd (H+1) i k Q (x*2⁻¹) +
      fxChar Q (-(x*2⁻¹)) *
        pieceEnd (H+1) (i+1) k (Q-1) (residueReduction (Nat.sub_le Q 1) (x*2⁻¹)) := by
  have h0 : headResidue Q [false] = 0 := by
    rw [headResidue, dyadicRed_boff (m := 0) _ _ (by norm_num [boff])]
    simp
  have h1 : headResidue Q [true] = 2⁻¹ := by
    rw [headResidue, dyadicRed_boff (m := 1) _ _ (by norm_num [boff])]
    simp
  have plus (f g : ResidueGroup Q → ℝ) :
      lawFT (fun y => f y + g y) x = lawFT f x + lawFT g x := by
    simp only [lawFT,fxDft,Complex.ofReal_add,add_mul,sum_add_distrib,mul_add]
  rw [pieceEnd,combine h hQ hq,plus]
  have a := lawFT_bT [false] (q:=Q) (by simp [ones]) (refHead Q (endings (H+1) i k)) x
  have b := lawFT_bT [true] (q:=Q) (by simpa [ones] using (show 1 ≤ Q from hQ))
    (refHead (Q-1) (endings (H+1) (i+1) k)) x
  let f := refHead Q (endings (H+1) i k)
  let g := refHead (Q-1) (endings (H+1) (i+1) k)
  have a' : lawFT (bT Q Q [false] f) x =
      (2:ℂ)⁻¹ * fxChar Q (-(headResidue Q [false] * x)) *
        lawFT f (residueReduction (le_refl Q) (x * 2⁻¹ ^ (1:ℕ))) := by
    simpa only [List.length_cons,List.length_nil,zero_add,pow_one] using! a
  have b' : lawFT (bT Q (Q-1) [true] g) x =
      (2:ℂ)⁻¹ * fxChar Q (-(headResidue Q [true] * x)) *
        lawFT g (residueReduction (Nat.sub_le Q 1) (x * 2⁻¹ ^ (1:ℕ))) := by
    simpa only [List.length_cons,List.length_nil,zero_add,pow_one] using! b
  rw [a',b',h0,h1,zero_mul,neg_zero,mul_comm (2⁻¹:ResidueGroup Q) x,residueReduction_self]
  simp [pieceEnd,f,g]
  ring

#print axioms split_ends
#print axioms end_bound
#print axioms end_step
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
