module

public import BookingGrid
public import Level.FixedTime.Census

/-!
# Stopping at the first crossing after the entrance

A live branch has yet to cross at any odd departure from the seed
onwards. Reduce the fresh first passage by pairs of doublings before
its last one. This preserves legality of the entire word and supplies
the canonical prefix required by the completion theorem.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Book

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t j D h q : ℕ} {u v w : BWord}

def Alive (N t : ℕ) (v : BWord) : Prop :=
  ∀ w, w <+: v → w.getLast? = some true → 2044 ≤ ones w → Yv w < crossingLevel N t

theorem Alive.prefix (ha : Alive N t u) (hw : w <+: u) : Alive N t w :=
  fun _ h => ha _ (h.trans hw)

open Classical in
noncomputable def stopped (A : Finset BWord) (α : BWord → ℝ) (N t : ℕ) (u : BWord) :=
  if Alive N t u then extendWeight A α u else 0

theorem stopped_seed (hA : Seed A) (hL : 1194 ≤ crossingLevel N t)
    (α : BWord → ℝ) (u : BWord) (hu : u ∈ A) : stopped A α N t u = α u := by
  have ha : Alive N t u := by
    intro w hp _ hd
    obtain ⟨h₁,h₂,_,h₃,_⟩ := hA u hu
    rw [Mid.end_unique hp (h₁.trans_le hd) h₂, Yv, h₁]
    have ht : (u.length : ℝ) ≤ 4223 := by exact_mod_cast h₃
    push_cast
    linarith only [ht,hL,L3_gt]
  rw [stopped, ite_eq_left ha, extendWeight_eq hA α hu (List.prefix_refl _)]

theorem stopped_weighted (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (N t : ℕ) : Weighted A (stopped A α N t) := by
  intro j hj u hu
  rw [stopped]
  split
  · exact extendWeight_weighted hA hα j hj u hu
  exact ⟨le_rfl,zero_le_one⟩

theorem stopped_decreasing (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (N t : ℕ) : Decreasing A (stopped A α N t) := by
  intro j hj u hu v hv
  by_cases h : Alive N t (u ++ v)
  · rw [stopped, ite_eq_left h, stopped, ite_eq_left (h.prefix (List.prefix_append _ _)),
      extendWeight_inherited hA α j hj u hu v hv]
  rw [stopped, ite_eq_right h]
  exact (stopped_weighted hA hα N t j hj.le u hu).1

theorem dropped (hA : Seed A) (hj : j < 256) (hu : u ∈ family A j)
    (hv : v ∈ block j u.length) (hd : stopped A α N t (u ++ v) ≠ stopped A α N t u) :
    Alive N t u ∧ ¬ Alive N t (u ++ v) := by
  constructor
  · by_contra bad
    have hn : ¬ Alive N t (u ++ v) := fun h => bad (h.prefix (List.prefix_append _ _))
    exact hd (by rw [stopped, ite_eq_right hn, stopped, ite_eq_right bad])
  intro he
  apply hd
  rw [stopped, ite_eq_left he, stopped, ite_eq_left (he.prefix (List.prefix_append _ _)),
    extendWeight_inherited hA α j hj u hu v hv]

theorem failed_prefix (ha : Alive N t u) (hb : ¬ Alive N t (u ++ v)) :
    ∃ w, w <+: v ∧ w.getLast? = some true ∧ crossingLevel N t - Yv u ≤ Yv w := by
  unfold Alive at hb
  push Not at hb
  obtain ⟨p,hp,he,hd,hc⟩ := hb
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append u v) with hh | ⟨w,rfl⟩
  · exact (hc.not_gt (ha p hh he hd)).elim
  have hn : w ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at he hd hc
    exact hc.not_gt (ha u (List.prefix_refl _) he hd)
  rw [List.getLast?_append_of_ne_nil u hn] at he
  rw [Yv_append] at hc
  obtain ⟨z,hz⟩ := hp
  rw [List.append_assoc] at hz
  exact ⟨w, ⟨z, List.append_cancel_left hz⟩, he, by linarith only [hc]⟩

private theorem before_tail {a : BWord} {ℓ : ℝ} (hw : IsFP ℓ (a ++ [true]))
    (hp : w <+: a) (he : w.getLast? = some true) : Yv w < ℓ := by
  obtain ⟨r,rfl⟩ := hp
  have hn : w ≠ [] := by rintro rfl; simp at he
  have hl := List.length_pos_iff.mpr hn
  rw [List.append_assoc] at hw
  have hbit : (w ++ (r ++ [true])).getD (w.length - 1) false = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getLast?_eq_getElem?,he]
    rfl
  simpa using hw.2.2 _ hl (by simp) hbit

private theorem join_live {a : BWord} (ha : Alive N t u)
    (hw : IsFP (crossingLevel N t - Yv u) (a ++ [true])) : Alive N t (u ++ a) := by
  intro w hp he hd
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append u a) with hh | ⟨z,rfl⟩
  · exact ha _ hh he hd
  by_cases hz : z = []
  · rw [hz,List.append_nil] at he hd ⊢
    exact ha u (List.prefix_refl _) he hd
  rw [List.getLast?_append_of_ne_nil u hz] at he
  obtain ⟨v,hv⟩ := hp
  rw [List.append_assoc] at hv
  have hg := before_tail hw (w := z) ⟨v,List.append_cancel_left hv⟩ he
  rw [Yv_append]
  linarith only [hg]

theorem count_word (i : CrossingIndex) : ones (crossingWord i) = ones i.1 + 1 := by
  simp [crossingWord, ones, List.count_replicate]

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

#print axioms stopped_decreasing
#print axioms failed_prefix
#print axioms reduce

end CollatzLocal.Narrow.Fourth.Book
end

