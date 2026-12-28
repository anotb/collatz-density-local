module

public import BookingReceipt

/-!
# Integration on the remaining trits

At fixed parent duration the first-passage condition is common to
all parents. Transfer each eligible suffix into the parent space.
Its mean is its fair binary probability times the original test mean.
The suffixes are prefix-free, so the probabilities sum to at most one.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Book

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

variable {D m t q j S : ℕ} {U V A : Finset BWord} {f : ResidueGroup D → ℝ}

private noncomputable def down (m : ℕ) (f : ResidueGroup D → ℝ) (x : ResidueGroup m) :=
  proj m f (x.val : ResidueGroup D)

private theorem down_eq (hm : m ≤ D) (f : ResidueGroup D → ℝ) :
    down m f ∘ residueReduction hm = proj m f := by
  funext x
  apply proj_eq_of_residueReduction_eq hm
  rw [residueReduction_natCast, ZMod.natCast_zmod_val]

private theorem down_avg (hm : m ≤ D) (f : ResidueGroup D → ℝ) :
    residueAvg m (down m f) = residueAvg D f := by
  rw [← residueAvg_comp_residueReduction hm, down_eq, residueAvg_proj]

private theorem down_cast (hm : m ≤ D) (f : ResidueGroup D → ℝ) (z : ℤ) :
    down m f (z : ResidueGroup m) = proj m f (z : ResidueGroup D) := by
  simpa only [Function.comp_apply, residueReduction_intCast] using congrFun (down_eq hm f) z

private noncomputable def transfer (V : Finset BWord) (q : ℕ) (f : ResidueGroup D → ℝ)
    (x : ResidueGroup q) :=
  ∑ w ∈ V, bT q (q - ones w) w (down (q - ones w) f) x

private theorem transfer_avg (hp : BPrefixFree V) (hc : ∀ w ∈ V, ones w ≤ q)
    (hq : q ≤ D) (hf : ∀ y, 0 ≤ f y) :
    residueAvg q (transfer V q f) ≤ residueAvg D f := by
  unfold transfer
  rw [residueAvg_sum V (fun w => bT q (q - ones w) w (down (q - ones w) f))]
  have he (w : BWord) (hw : w ∈ V) :
      residueAvg q (bT q (q - ones w) w (down (q - ones w) f)) =
        ((2 : ℝ) ^ w.length)⁻¹ * residueAvg D f := by
    rw [residueAvg_bT (by have := hc w hw; omega),
      down_avg ((Nat.sub_le _ _).trans hq)]
  rw [sum_congr rfl he, ← sum_mul]
  exact mul_le_of_le_one_left
    (by rw [residueAvg_def]; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => hf x))
    (bmass_le_one hp)

private theorem slice (hp : BPrefixFree V) (hc : ∀ w ∈ V, ones w ≤ q)
    (hq : q ≤ D) (hf : ∀ y, 0 ≤ f y) (hsp : Spaced q (0.376 / Active.scale) t U) :
    Active.scale * ∑ u ∈ U, ∑ w ∈ V, test t (q - ones w) f (u ++ w) ≤
      0.376 * residueAvg D f := by
  have ht (x : ResidueGroup q) : 0 ≤ transfer V q f x :=
    sum_nonneg fun _ _ => bT_nonneg (fun _ => proj_nonneg _ hf _) _
  have hs := hsp (transfer V q f)
  simp only [abs_of_nonneg (ht _)] at hs
  have he (u : BWord) :
      (∑ w ∈ V, test t (q - ones w) f (u ++ w)) =
        rawTerm t u * transfer V q f ((bsrc u t).num : ResidueGroup q) := by
    rw [transfer,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [test, ← down_cast ((Nat.sub_le _ _).trans hq)]
    exact Mid.transfer_raw (by have := hc w hw; omega) _
  rw [sum_congr rfl (fun u _ => he u)]
  refine (mul_le_mul_of_nonneg_left hs Active.scale_pos.le).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ Active.scale_pos.ne']
  exact mul_le_mul_of_nonneg_left (transfer_avg hp hc hq hf) (by norm_num)

theorem integrate (hA : Seed A) (ht : 1 ≤ t) (hj : j < 256)
    (hsub : U ⊆ family A j) {I : Finset ℕ} (hI : ∀ u ∈ U, u.length ∈ I)
    (hw : I ⊆ window j) {F : ℕ → Finset BWord} (hp : ∀ S, BPrefixFree (F S))
    (hc : ∀ S, ∀ w ∈ F S, ones w ≤ q) (hq : q ≤ D) (hu : q ≤ nextQ j)
    (hf : ∀ y, 0 ≤ f y) :
    Active.scale * ∑ u ∈ U, ∑ w ∈ F u.length, test t (q - ones w) f (u ++ w) ≤
      (0.376 * I.card) * residueAvg D f := by
  rw [← sum_fiberwise_of_maps_to (s := U) (t := I) (g := List.length) hI,
      mul_sum, mul_comm (0.376 : ℝ), mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun S hS => ?_
  have hs : Spaced q (0.376 / Active.scale) t (U.filter fun u => u.length = S) := by
    intro g
    refine le_trans ?_ (row_spaced hA ht hj hu (hw hS) g)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ =>
      mul_nonneg (rawTerm_nonneg _ _) (abs_nonneg _))
    exact filter_subset_filter _ hsub
  have he (u : BWord) (hm : u ∈ U.filter fun v => v.length = S) :
      (∑ w ∈ F u.length, test t (q - ones w) f (u ++ w)) =
        ∑ w ∈ F S, test t (q - ones w) f (u ++ w) := by
    rw [(mem_filter.mp hm).2]
  rw [sum_congr rfl he]
  exact slice (hp S) (hc S) hq hf hs

#print axioms integrate

end CollatzLocal.Narrow.Fourth.Book
end
