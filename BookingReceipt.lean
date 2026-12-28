module

public import BookingWord

/-!
# Summing bookings on disjoint ranges of odd counts

The precision after a first crossing can differ among blocks. Keep
the precision as a function of the original crossing word. The
canonical word is needed only when closing the account.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Book

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

variable {N t a b c D : ℕ} {M M' W W' : ℝ}

noncomputable def test (t m : ℕ) (f : ResidueGroup D → ℝ) (w : BWord) :=
  rawTerm t w * proj m f ((bsrc w t).num : ResidueGroup D)

def Receipt (D N t a b : ℕ) (M W : ℝ) : Prop :=
  ∃ (P : Finset BWord) (m : BWord → ℕ),
    (∀ w ∈ P, a < ones w ∧ ones w ≤ b ∧ m w ≤ D ∧
      (BValid (t : ℚ) w → ∃ i : CrossingIndex, crossingWord i = w ∧ First N t i.1)) ∧
    M ≤ Active.scale * ∑ w ∈ P, Mid.credit t (m w) w ∧
    ∀ f : ResidueGroup D → ℝ, (∀ y, 0 ≤ f y) →
      Active.scale * ∑ w ∈ P, test t (m w) f w ≤ W * residueAvg D f

theorem Receipt.empty (D N t a b : ℕ) : Receipt D N t a b 0 0 :=
  ⟨∅, fun _ => 0, by simp, by simp, by simp⟩

theorem Receipt.join (h : Receipt D N t a b M W) (h' : Receipt D N t b c M' W') (hab : a ≤ b) (hbc : b ≤ c) :
    Receipt D N t a c (M + M') (W + W') := by
  classical
  obtain ⟨P,m,hp,hm,hw⟩ := h
  obtain ⟨Q,n,hq,hn,hv⟩ := h'
  have dis : Disjoint P Q := disjoint_left.mpr fun w hu hv =>
    not_lt.mpr (hp w hu).2.1 (hq w hv).1
  let k (w : BWord) := if w ∈ P then m w else n w
  have sum (F : ℕ → BWord → ℝ) :
      (∑ w ∈ P ∪ Q, F (k w) w) =
        (∑ w ∈ P, F (m w) w) + ∑ w ∈ Q, F (n w) w := by
    rw [sum_union dis]
    exact congrArg₂ (· + ·) (sum_congr rfl fun w hu => by simp only [k, ite_eq_left hu])
      (sum_congr rfl fun w hv => by simp only [k, ite_eq_right (disjoint_right.mp dis hv)])
  refine ⟨P ∪ Q, k, ?_, ?_, ?_⟩
  · intro w hs
    rcases mem_union.mp hs with hu | hv
    · simp only [k, ite_eq_left hu]
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hp w hu
      exact ⟨h₁,h₂.trans hbc,h₃,h₄⟩
    simp only [k, ite_eq_right (disjoint_right.mp dis hv)]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hq w hv
    exact ⟨hab.trans_lt h₁,h₂,h₃,h₄⟩
  · rw [sum (Mid.credit t),mul_add]
    exact add_le_add hm hn
  intro f hf
  rw [sum (fun d w => test t d f w),mul_add,add_mul]
  exact add_le_add (hw f hf) (hv f hf)

theorem Receipt.finish (h : Receipt D N t a b M W) (hm : 0.00465 - 1 / 10 ^ 12 ≤ M)
    (hw : W ≤ 1029134.184) : Bookings D N t := by
  classical
  obtain ⟨P,m,hp,ha,hb⟩ := h
  let R := P.filter fun w => BValid (t : ℚ) w
  have hex (w : BWord) (hr : w ∈ R) : ∃ i, crossingWord i = w ∧ First N t i.1 :=
    (hp w (mem_filter.mp hr).1).2.2.2 (mem_filter.mp hr).2
  choose! index hi using hex
  have inj : Set.InjOn index (R : Set BWord) := fun x hx y hy he =>
    (hi x hx).1.symm.trans ((congrArg crossingWord he).trans (hi y hy).1)
  have sum (F : ℕ → ℤ → ℝ) :
      (∑ i ∈ R.image index, crossingPrice i * F (m (crossingWord i)) (crossingSource t i)) =
        Active.scale * ∑ w ∈ P, rawTerm t w * F (m w) (bsrc w t).num := by
    have he : (∑ w ∈ R, rawTerm t w * F (m w) (bsrc w t).num) =
        ∑ w ∈ P, rawTerm t w * F (m w) (bsrc w t).num := by
      refine sum_subset (filter_subset _ _) fun w hu hn => ?_
      have hz : ¬ BValid (t : ℚ) w := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
      simp [rawTerm,hz]
    rw [sum_image inj, ← he,mul_sum]
    refine sum_congr rfl fun w hr => ?_
    rw [crossingPrice,crossingSource,(hi w hr).1,rawTerm,ite_eq_left (mem_filter.mp hr).2,Active.scale,
      mul_assoc (3 * 2^65 : ℝ)]
  refine ⟨R.image index, crossingPrice, fun i => m (crossingWord i), ?_, fun _ _ => le_rfl,
    fun i _ => (crossingPrice_pos i).le, ?_, ?_, ?_⟩
  · intro i h
    obtain ⟨w,hr,rfl⟩ := mem_image.mp h
    exact (hi w hr).2
  · intro i h
    obtain ⟨w,hr,rfl⟩ := mem_image.mp h
    rw [(hi w hr).1]
    exact (hp w (mem_filter.mp hr).1).2.2.1
  · rw [sum (fun d y => refDensity d (y : ResidueGroup d))]
    exact hm.trans ha
  intro f hf
  rw [sum (fun d y => proj d f (y : ResidueGroup D))]
  exact (hb f hf).trans (mul_le_mul_of_nonneg_right hw
    (by rw [residueAvg_def]; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => hf x)))

#print axioms Receipt.join
#print axioms Receipt.finish

end CollatzLocal.Narrow.Fourth.Book
end

