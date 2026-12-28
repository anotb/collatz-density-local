module

public import WideGrid
import all BookingWord

/-!
# Booking the first passage up to the wider horizon

All weights, tips and continuation precisions are the original ones.
Only the upper bound on the number of odd departures has changed.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Wide

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

open Book (Alive join_live count_word test)

variable {N t a b c D : ℕ} {M M' W W' : ℝ} {u w : BWord}

theorem reduce (ha : Alive N t u) (hd : 2044 ≤ ones u)
    (hu : u.getLast? = some true) (hw : IsFP (crossingLevel N t - Yv u) w)
    (hv : BValid (t : ℚ) (u ++ w)) (ho : (boff (u ++ w) : ℝ) ≤ 63 / 64)
    (hk : ones (u ++ w) ≤ horizon N t) :
    ∃ i : CrossingIndex, crossingWord i = u ++ w ∧ First N t i.1 := by
  let ℓ := crossingLevel N t - Yv u
  have hl : 0 < ℓ := sub_pos.mpr (ha u (List.prefix_refl _) hu hd)
  have hf : w ∈ FT ℓ w.length ⌈ovs w ℓ⌉₊ := mem_FT.mpr ⟨le_rfl, hw, Nat.le_ceil _⟩
  obtain ⟨x,hx,he,r,hr⟩ := exists_reduce hl hf
  have hp := (mem_FT.mp hx).2.1
  obtain ⟨z,rfl⟩ := List.getLast?_eq_some_iff.mp hp.1
  let i : CrossingIndex := (u ++ z,r)
  have hi : crossingWord i = u ++ w := by
    simp only [i,crossingWord,hr,liftWord,List.dropLast_concat,List.append_assoc]
  have hv' : BValid (t : ℚ) ((u ++ z) ++ [true]) := by
    have ho' : ((u ++ z) ++ [true]).getLast? = some true := by simp
    have hv'' := bvalid_liftWord_iff ho' r (t : ℤ)
    rw [Int.cast_natCast,liftWord,List.dropLast_concat,List.append_assoc (u ++ z)] at hv''
    rw [← hi] at hv
    exact hv''.mp hv
  have ho' : (boff (u ++ z) : ℝ) ≤ 63 / 64 := by
    rw [← hi] at ho
    unfold crossingWord at ho
    rw [boff_append, Rat.cast_add, Rat.cast_mul] at ho
    exact (le_add_of_nonneg_right (mul_nonneg (Rat.cast_nonneg.mpr (bwt_pos _).le)
      (Rat.cast_nonneg.mpr (boff_nonneg _)))).trans ho
  rw [← hi,count_word] at hk
  refine ⟨i,hi,hv',ho',by change 2044 ≤ ones (u ++ z); rw [ones_append]; omega,hk,
    fun w hw hlast hd' => join_live ha hp _ hw hlast hd'.le,?_,?_⟩
  · change crossingLevel N t ≤ Yv ((u ++ z) ++ [true])
    rw [List.append_assoc,Yv_append]
    have := hp.2.1
    unfold ℓ at this
    linarith only [this]
  change Yv ((u ++ z) ++ [true]) < crossingLevel N t + 2
  rw [List.append_assoc,Yv_append]
  unfold ovs ℓ at he
  linarith only [he]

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

#print axioms reduce
#print axioms Receipt.join
#print axioms Receipt.finish

end CollatzLocal.Narrow.Fourth.Wide
end
