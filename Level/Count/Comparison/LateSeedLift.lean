module

public import Level.Count.Comparison.LateSeed
public import Level.Count.Comparison.LateSeedDefs
public import Level.Five.HeadCutVisitFair

/-!
# Lifting the lower visit bound through a family of prefixes

At the kth one, any suffix has its fair mass in projection to k trits.
The family of stopped prefixes has no overlap, even at unequal lengths.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {ℓ : ℝ} {k h i D : ℕ} {A : Finset BWord}

/-- Two words ending at the kth one cannot properly extend each other. -/
theorem seed_prefix_free (hA : ∀ w ∈ A, ones w = k ∧ w.getLast? = some true) :
    BPrefixFree A := by
  rintro u hu v hv ⟨w, rfl⟩
  by_cases hw : w = []
  · simp [hw]
  have he := (hA u hu).1
  obtain ⟨ho, ht⟩ := hA _ hv
  rw [List.getLast?_append_of_ne_nil u hw] at ht
  obtain ⟨z, rfl⟩ := List.getLast?_eq_some_iff.mp ht
  rw [ones_append, ones_append, show ones [true] = 1 by rfl] at ho
  omega

/-- Sum extensions by their unique prefix. The suffix family may depend on the prefix. -/
theorem seed_prefix_sum (hA : BPrefixFree A) (V : BWord → Finset BWord)
    {α : Type*} [AddCommMonoid α] (f : BWord → α) :
    ∑ x ∈ A.biUnion (fun w => (V w).image (fun v => w ++ v)), f x =
      ∑ w ∈ A, ∑ v ∈ V w, f (w ++ v) := by
  rw [sum_biUnion]
  · refine sum_congr rfl fun w _ => ?_
    exact sum_image (fun _ _ _ _ he => List.append_cancel_left he)
  intro u hu v hv hne
  refine disjoint_left.mpr fun w hwu hwv => ?_
  obtain ⟨a, _, ha⟩ := mem_image.mp hwu
  obtain ⟨b, _, hb⟩ := mem_image.mp hwv
  have hup : u <+: w := ⟨a, ha⟩
  have hvp : v <+: w := ⟨b, hb⟩
  rcases List.prefix_or_prefix_of_prefix hup hvp with h | h
  · exact hne (hA u hu v hv h)
  exact hne (hA v hv u hu h).symm

private theorem seed_visit_piece (hp : BPrefixFree A)
    (hc : ∀ w ∈ A, ones w = k ∧ w.length < lateB ℓ k)
    (hi : k < i) (hD : i ≤ D) (y : ResidueGroup D) :
    (∑ w ∈ A, reachProb ℓ k w.length i * bT D 0 w (fun _ => 1) y) ≤
      ∑ u ∈ visitAt ℓ i, proj k (bT D 0 u (fun _ => 1)) y := by
  let V (w : BWord) := visitAfter ℓ k w.length i
  have ht (w : BWord) (hw : w ∈ A) : w.length ≤ lateB ℓ i :=
    (hc w hw).2.le.trans (VisitFuture.lateB_mono ℓ hi.le)
  have hsub : A.biUnion (fun w => (V w).image (fun v => w ++ v)) ⊆ visitAt ℓ i := by
    intro u hu
    obtain ⟨w, hw, hmem⟩ := mem_biUnion.mp hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hmem
    obtain ⟨hl, ho, he⟩ := mem_visitAfter.mp hv
    have hn : v ≠ [] := by rintro rfl; simp at ho; omega
    rw [mem_visitAt, List.length_append, hl, Nat.add_sub_of_le (ht w hw), ones_append,
      (hc w hw).1, List.getLast?_append_of_ne_nil w hn]
    exact ⟨rfl, ho, he.resolve_left hn⟩
  calc
    _ = ∑ u ∈ A.biUnion (fun w => (V w).image (fun v => w ++ v)),
        proj k (bT D 0 u (fun _ => 1)) y := by
      rw [seed_prefix_sum hp V]
      refine sum_congr rfl fun w hw => ?_
      rw [← bmass_visitAfter (ht w hw) k, bmass, sum_mul]
      refine sum_congr rfl fun v hv => ?_
      have ho : ones w + ones v ≤ D := by
        rw [(hc w hw).1, (mem_visitAfter.mp hv).2.1]
        exact hD
      rw [← (hc w hw).1, proj_bT_append_ones ho, one_div_pow, one_div]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      proj_nonneg k (bT_nonneg (fun _ => zero_le_one)) y

/-- Unrestricted terminal visits dominate a quarter of the mass of any
family stopped at the kth one whose clocks obey the two endpoint tests. -/
theorem late_seed_lift (hℓ : 0 ≤ ℓ) (hkh : k < h) (hD : h ≤ D)
    (hA : ∀ w ∈ A, ones w = k ∧ w.getLast? = some true ∧
      w.length < lateB ℓ k ∧ lateB ℓ h ≤ w.length + 2 * (h - k)) (y : ResidueGroup D) :
    1 / 4 * groupMass D A y ≤ proj k (groupMass D (lateVisits ℓ k h)) y := by
  have hp := seed_prefix_free (A := A) (k := k) fun w hw => ⟨(hA w hw).1, (hA w hw).2.1⟩
  rw [proj_groupMass_apply, sum_lateVisits, groupMass, mul_sum]
  calc
    _ ≤ ∑ w ∈ A, (∑ i ∈ Ioc k h, reachProb ℓ k w.length i) * bT D 0 w (fun _ => 1) y := by
      refine sum_le_sum fun w hw => ?_
      obtain ⟨_, _, ht, hu⟩ := hA w hw
      exact mul_le_mul_of_nonneg_right (late_seed_gain hℓ hkh ht hu)
        (bT_nonneg (fun _ => zero_le_one) y)
    _ = ∑ i ∈ Ioc k h, ∑ w ∈ A, reachProb ℓ k w.length i * bT D 0 w (fun _ => 1) y := by
      simp only [sum_mul]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi, hu⟩ := mem_Ioc.mp hi
      exact seed_visit_piece hp (fun w hw => ⟨(hA w hw).1, (hA w hw).2.2.1⟩)
        hi (hu.trans hD) y

end CollatzLocal.Narrow
end
