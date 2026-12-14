module

public import Level.Count.Comparison.LateGrid
public import Level.Count.Comparison.LateInput
public import Level.Count.Comparison.LateSeedLift

public import Level.Five.ParentPair
public import Level.Five.FiltersLow

/-!
# Moving the prefix of a projected word

A projection through the qth one assigns ordinary transfer weight
through that one and fair weight to every remaining bit. In particular
one may change the parent at any earlier one without changing the sum.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {t U k q : ℕ} {u v w : BWord}

noncomputable def lateApply (t U k : ℕ) (u w : BWord) : ℝ :=
  rawTerm t u * proj k (bT U 0 w (fun _ => 1)) ((bsrc u t).num : ResidueGroup U)

noncomputable def lateTest (t U k : ℕ) (u : BWord) (V : Finset BWord) : ℝ :=
  rawTerm t u * proj k (groupMass U V) ((bsrc u t).num : ResidueGroup U)

theorem lateTest_sum (t U k : ℕ) (u : BWord) (V : Finset BWord) :
    lateTest t U k u V = ∑ w ∈ V, lateApply t U k u w := by
  rw [lateTest, proj_groupMass_apply, mul_sum]
  rfl

theorem lateApply_nonneg (t U k : ℕ) (u w : BWord) : 0 ≤ lateApply t U k u w :=
  mul_nonneg (rawTerm_nonneg _ _) (proj_nonneg k (bT_nonneg fun _ => zero_le_one) _)

theorem lateApply_exact (hk : ones w ≤ k) (hU : ones w ≤ U) :
    lateApply t U k u w = rawTerm t (u ++ w) := by
  have he := weigh_word (D := U) (V := {w}) t u (fun v hv => (mem_singleton.mp hv).symm ▸ hU)
  rw [groupMass, sum_singleton, sum_singleton] at he
  rw [lateApply, proj_bT_of_le (show 0 + ones w ≤ k by omega)]
  exact he

theorem lateApply_cut (hU : ones w + ones v ≤ U) :
    lateApply t U (ones w) u (w ++ v) =
      (1/2 : ℝ) ^ v.length * rawTerm t (u ++ w) := by
  have he := lateApply_exact (u := u) (w := w) (t := t) (k := ones w) le_rfl
    (show ones w ≤ U by omega)
  rw [lateApply, proj_bT_ones] at he
  rw [lateApply, proj_bT_append_ones hU, ← he, mul_left_comm]

theorem late_split_count (hk : k ≤ ones w) :
    ∃ x y : BWord, w = x ++ y ∧ ones x = k := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp [ones] at hk ⊢; omega⟩
  | append_singleton w b ih =>
    by_cases h : k ≤ ones w
    · obtain ⟨x,y,rfl,hx⟩ := ih h
      exact ⟨x,y ++ [b], List.append_assoc ..,hx⟩
    refine ⟨w ++ [b], [], by simp, ?_⟩
    rw [ones_append] at hk ⊢
    have hb : ones [b] ≤ 1 := ones_le_length _
    omega

theorem lateApply_move (hv : ones v ≤ q) (hU : ones v + ones w ≤ U) :
    lateApply t U q u (v ++ w) = lateApply t U (q - ones v) (u ++ v) w := by
  rcases le_total (ones w) (q - ones v) with hw | hw
  · rw [lateApply_exact (by rw [ones_append]; omega) (by rw [ones_append]; omega),
      lateApply_exact hw (by omega), List.append_assoc]
  obtain ⟨x,y,rfl,hx⟩ := late_split_count hw
  rw [ones_append] at hU
  have hxy := lateApply_cut (t := t) (u := u) (w := v ++ x) (v := y)
    (show ones (v ++ x) + ones y ≤ U by rw [ones_append]; omega)
  rw [ones_append, hx, Nat.add_sub_of_le hv, List.append_assoc] at hxy
  have hxy' := lateApply_cut (t := t) (u := u ++ v) (w := x) (v := y)
    (show ones x + ones y ≤ U by omega)
  rw [hx, List.append_assoc] at hxy'
  rw [hxy, hxy']

theorem lateTest_exact {V : Finset BWord} (hk : ∀ w ∈ V, ones w ≤ k) (hU : k ≤ U) :
    lateTest t U k u V = ∑ w ∈ V, rawTerm t (u ++ w) := by
  rw [lateTest_sum]
  exact sum_congr rfl fun w hw => lateApply_exact (hk w hw) ((hk w hw).trans hU)

end CollatzLocal.Narrow
end

/-!
# Prefix families after the restart

A fresh block stops at a fixed number of ones. Its total duration
may vary. The retained range is the increase of the cumulative window,
so every allowed extension moves to the next cumulative window.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {j k h : ℕ} {u v w : BWord} {W : Finset BWord}

def lateSpan (j : ℕ) : ℕ := 2 * lateStep j + lateGap j

def lateFresh (j : ℕ) : Finset BWord :=
  (wordsUpTo (lateSpan j)).filter fun v =>
    ones v = lateStep j ∧ v.getLast? = some true ∧ 2 * lateStep j ≤ v.length + lateGap j

def lateNext (j : ℕ) (W : Finset BWord) : Finset BWord :=
  W.biUnion fun u => (lateFresh j).image fun v => u ++ v

def lateMiss (j : ℕ) : Finset BWord :=
  (allWords (lateSpan j)).filter fun w => ones (w.take (2 * lateStep j + lateGap j)) <
    lateStep j ∨ lateStep j ≤ ones (w.take (2 * lateStep j - lateGap j - 1))

theorem mem_lateFresh : v ∈ lateFresh j ↔
    v.length ≤ lateSpan j ∧ ones v = lateStep j ∧ v.getLast? = some true ∧
      2 * lateStep j ≤ v.length + lateGap j := by
  rw [lateFresh, mem_filter, mem_wordsUpTo]

theorem lateFresh_free (j : ℕ) : BPrefixFree (lateFresh j) :=
  seed_prefix_free (k := lateStep j) fun _ hv =>
    ⟨(mem_lateFresh.mp hv).2.1, (mem_lateFresh.mp hv).2.2.1⟩

theorem sum_lateNext (hW : BPrefixFree W) (j : ℕ)
    {α : Type*} [AddCommMonoid α] (f : BWord → α) :
    ∑ x ∈ lateNext j W, f x = ∑ u ∈ W, ∑ v ∈ lateFresh j, f (u ++ v) :=
  seed_prefix_sum hW (fun _ => lateFresh j) f

private theorem exists_last (hk : 0 < k) (h : k ≤ ones w) :
    ∃ v : BWord, v <+: w ∧ ones v = k ∧ v.getLast? = some true := by
  induction w using List.reverseRecOn with
  | nil => simp only [ones_nil] at h; omega
  | append_singleton w b ih =>
    by_cases he : k ≤ ones w
    · obtain ⟨v,hv,ha,hb⟩ := ih he
      exact ⟨v,hv.trans (List.prefix_append _ _),ha,hb⟩
    cases b
    · rw [ones_append, show ones [false] = 0 by rfl] at h
      omega
    rw [ones_append, show ones [true] = 1 by rfl] at h
    exact ⟨w ++ [true], List.prefix_rfl, by
      rw [ones_append, show ones [true] = 1 by rfl]
      omega, List.getLast?_eq_some_iff.mpr ⟨w,rfl⟩⟩

theorem lateMiss_or_prefix (j : ℕ) (hw : lateSpan j ≤ w.length) :
    w.take (lateSpan j) ∈ lateMiss j ∨ ∃ v ∈ lateFresh j, v <+: w := by
  by_cases hh : w.take (lateSpan j) ∈ lateMiss j
  · exact Or.inl hh
  have hf : w.take (lateSpan j) ∈ allWords (lateSpan j) := by
    rw [mem_allWords, List.length_take, min_eq_left hw]
  have hm : 2 * lateStep j - lateGap j - 1 ≤ lateSpan j := by unfold lateSpan; omega
  rw [lateMiss, mem_filter] at hh
  have ht := not_and.mp hh hf
  rw [List.take_take, List.take_take, min_eq_left hm,
    show min (2 * lateStep j + lateGap j) (lateSpan j) = lateSpan j from min_self _] at ht
  obtain ⟨ha,hb⟩ := not_or.mp ht
  have hp : 0 < lateStep j := Nat.sub_pos_of_lt (lateD_lt j)
  obtain ⟨v,hv,he,hl⟩ := exists_last hp (le_of_not_gt ha)
  have hlen := hv.length_le
  rw [List.length_take, min_eq_left hw] at hlen
  have hs := hv.trans (List.take_prefix (lateSpan j) w)
  refine Or.inr ⟨v, mem_lateFresh.mpr ⟨hlen,he,hl,?_⟩, hs⟩
  by_contra! hx
  have hsmall : v.length ≤ 2 * lateStep j - lateGap j - 1 := by omega
  obtain ⟨r,rfl⟩ := hs
  apply hb
  rw [List.take_append, List.take_of_length_le hsmall, ones_append, he]
  exact Nat.le_add_right _ _

noncomputable def lateBad (j : ℕ) (ℓ : ℝ) (k h : ℕ) : Finset BWord :=
  (lateVisits ℓ k h).filter fun w => w.take (lateSpan j) ∈ lateMiss j

theorem lateBad_mass (j : ℕ) (ℓ : ℝ) (k h D : ℕ) :
    groupMass D (lateBad j ℓ k h) = visitMass D ℓ (lateSpan j) (lateMiss j) k h := by
  funext y
  rw [groupMass, lateBad, sum_filter, sum_lateVisits, visitMass]
  refine sum_congr rfl fun i _ => ?_
  rw [groupMass, visitHead, sum_filter]

end CollatzLocal.Narrow
end

/-!
# Reparenting the uncompleted visits

After increasing the projection, the visits up to that count are exact.
For the remaining visits discard the exceptional prefix and move each
survivor to the next parent. No time averaging is used in this step.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {ℓ : ℝ} {k q t U h j : ℕ} {u v w : BWord}

noncomputable def lateShift (ℓ : ℝ) (v : BWord) : ℝ :=
  ℓ - (v.length : ℝ) + L3 * ones v

theorem lateShift_b (ℓ : ℝ) (v w : BWord) :
    lateB (lateShift ℓ v) (ones w) = lateB ℓ (ones (v ++ w)) - v.length := by
  rw [lateB, lateB, ← Nat.ceil_sub_natCast, ones_append, Nat.cast_add, lateShift]
  congr 1
  ring

theorem lateShift_append (ℓ : ℝ) (u v : BWord) :
    lateShift (lateShift ℓ u) v = lateShift ℓ (u ++ v) := by
  simp only [lateShift, ones_append, List.length_append, Nat.cast_add]
  ring

theorem lateShift_mem (hv : ones v ≤ q) (hw : v ++ w ∈ lateVisits ℓ q h) :
    w ∈ lateVisits (lateShift ℓ v) (q - ones v) (h - ones v) := by
  obtain ⟨ha,hb,hl,he⟩ := mem_lateVisits.mp hw
  rw [ones_append] at ha hb
  rw [List.length_append] at hl
  have hn : w ≠ [] := by
    rintro rfl
    rw [ones_nil] at ha
    omega
  rw [List.getLast?_append_of_ne_nil v hn] at he
  refine mem_lateVisits.mpr ⟨by omega,by omega,?_,he⟩
  rw [lateShift_b, ← hl, Nat.add_sub_cancel_left]

theorem late_test_split (hk : k ≤ q) (hU : q ≤ U) (u : BWord) (t h : ℕ) (ℓ : ℝ) :
    lateTest t U q u (lateVisits ℓ k h) =
      (∑ w ∈ lateVisits ℓ k (min q h), rawTerm t (u ++ w)) +
      lateTest t U q u (lateVisits ℓ q h) := by
  have h₁ : lateVisits ℓ k h = lateVisits ℓ k (min q h) ∪ lateVisits ℓ q h := by
    ext v
    simp only [mem_union, mem_lateVisits]
    grind
  have h₂ : Disjoint (lateVisits ℓ k (min q h)) (lateVisits ℓ q h) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have hh := (mem_lateVisits.mp hv).2.1
    have ht := (mem_lateVisits.mp hw).1
    omega
  rw [h₁, lateTest_sum, sum_union h₂, ← lateTest_sum, ← lateTest_sum]
  rw [lateTest_exact (k := q) (V := lateVisits ℓ k (min q h))
    (fun _ hw => (mem_lateVisits.mp hw).2.1.trans (min_le_left _ _)) hU]

theorem late_reparent (hq : lateStep j ≤ q) (hU : h ≤ U)
    (hL : ∀ w ∈ lateVisits ℓ q h, lateSpan j ≤ w.length) (u : BWord) (t : ℕ) :
    lateTest t U q u (lateVisits ℓ q h) ≤
      lateTest t U q u (lateBad j ℓ q h) +
      ∑ v ∈ lateFresh j, lateTest t U (q - ones v) (u ++ v)
        (lateVisits (lateShift ℓ v) (q - ones v) (h - ones v)) := by
  let V (v : BWord) := lateVisits (lateShift ℓ v) (q - ones v) (h - ones v)
  let C := (lateFresh j).biUnion fun v => (V v).image fun w => v ++ w
  have hs : lateVisits ℓ q h ⊆ lateBad j ℓ q h ∪ C := by
    intro w hw
    rcases lateMiss_or_prefix j (hL w hw) with hb | ⟨v,hv,x,rfl⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,hb⟩)
    · have hh := (mem_lateFresh.mp hv).2.1.le.trans hq
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨v,hv,mem_image.mpr ⟨x,lateShift_mem hh hw,rfl⟩⟩)
  have hn := lateApply_nonneg t U q u
  rw [lateTest_sum, lateTest_sum]
  refine (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hn _).trans ?_
  have hu : ∑ x ∈ lateBad j ℓ q h ∪ C, lateApply t U q u x ≤
      (∑ x ∈ lateBad j ℓ q h, lateApply t U q u x) + ∑ x ∈ C, lateApply t U q u x :=
    by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => hn _))
  refine hu.trans (add_le_add le_rfl (le_of_eq ?_))
  unfold C
  rw [seed_prefix_sum (lateFresh_free j) V]
  refine sum_congr rfl fun v hv => ?_
  rw [lateTest_sum]
  refine sum_congr rfl fun w hw => ?_
  have ht := (mem_lateFresh.mp hv).2.1.le.trans hq
  have h₁ := (mem_lateVisits.mp hw).1
  have h₂ := (mem_lateVisits.mp hw).2.1
  exact lateApply_move ht (by omega)

end CollatzLocal.Narrow
end
