module

public import Level.Count.Comparison.ErrorVariation
public import Level.Count.Comparison.ErrorCount
public import Level.Count.Comparison.ErrorPrefix
public import Level.Count.Comparison.ErrorExcess

/-!
# Retained events and first crossings

Complete an event to a common binary time. On the part lost at a first
crossing, the original restriction either has already been satisfied or
continues as a restriction on the remaining bits. This decomposition is
pointwise on the residue group.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five HeadRow

variable {A : Finset BWord} {u v : BWord} {q H k : ℕ} {B : ℝ}

def trim (A : Finset BWord) (H : ℕ) : Finset BWord := A.filter fun w => w.length ≤ H
def complete (A : Finset BWord) (H : ℕ) : Finset BWord :=
  (allWords H).filter fun w => ∃ v ∈ A, v <+: w

theorem Front.trim (ha : Front A k) (H : ℕ) : Front (Renew.trim A H) k := by
  have h (w : BWord) (hw : w ∈ Renew.trim A H) := (mem_filter.mp hw).1
  exact ⟨fun _ hu _ hv => ha.1 _ (h _ hu) _ (h _ hv), fun _ hu => ha.2 _ (h _ hu)⟩

theorem trim_length (A : Finset BWord) (H : ℕ) :
    ∀ w ∈ trim A H, w.length ≤ H := fun _ hw => (mem_filter.mp hw).2

private theorem take_fewer (ha : Front A k) (hv : v ∈ A) (hl : H < v.length) :
    ones (v.take H) < k := by
  obtain ⟨hc, he⟩ := ha.2 v hv
  have hn := he.resolve_left (by rintro rfl; simp at hl)
  have hd : v.drop H ≠ [] := by
    intro hz
    have h₁ := congrArg List.length hz
    rw [List.length_drop, List.length_nil] at h₁
    omega
  have ht := List.take_append_drop H v
  have hg : (v.drop H).getLast? = some true := by
    rw [← List.getLast?_append_of_ne_nil (v.take H) hd, ht, hn]
  obtain ⟨z, hz⟩ := List.getLast?_eq_some_iff.mp hg
  rw [← ht, ones_append, hz, ones_append, show ones [true] = 1 by rfl] at hc
  omega

theorem trim_loss (ha : Front A k) (H : ℕ) :
    bmass A - bmass (trim A H) ≤ lateFee k H := by
  let N := A.sup List.length + H
  have ha' (w : BWord) (hw : w ∈ A) : w.length ≤ N :=
    (show w.length ≤ A.sup List.length from le_sup hw).trans (Nat.le_add_right _ _)
  have ht' (w : BWord) (hw : w ∈ trim A H) : w.length ≤ N := ha' w (mem_filter.mp hw).1
  rw [prefix_cover_mass ha.1 ha', prefix_cover_mass (ha.trim H).1 ht', lateFee,
    ← fair_take_mass (show H ≤ N by unfold N; omega) (fun w => ones w < k)]
  simp only [bmass, sum_filter, ← sum_sub_distrib]
  refine sum_le_sum fun w _ => ?_
  by_cases h : ∃ v ∈ A, v <+: w
  · rw [ite_eq_left h]
    obtain ⟨v, hv, z, rfl⟩ := h
    by_cases hl : v.length ≤ H
    · have hf : ∃ u ∈ trim A H, u <+: v ++ z :=
        ⟨v, mem_filter.mpr ⟨hv, hl⟩, List.prefix_append _ _⟩
      rw [ite_eq_left hf, sub_self]
      split <;> positivity
    · rw [List.take_append_of_le_length (by omega), ite_eq_left (take_fewer ha hv (by omega))]
      exact sub_le_self _ (by split <;> positivity)
  · rw [ite_eq_right h]
    exact (sub_nonpos.mpr (by split <;> positivity)).trans (by split <;> positivity)

theorem refHead_complete (ha : BPrefixFree A) (hH : ∀ w ∈ A, w.length ≤ H) (hq : H ≤ q) :
    refHead q (complete A H) = refHead q A := by
  have hc (w : BWord) (hw : w ∈ complete A H) : w.length = H :=
    mem_allWords.mp (mem_filter.mp hw).1
  have hd (w : BWord) (hw : w ∈ complete A H) : ones w ≤ q :=
    (ones_le_length w).trans ((hc w hw).trans_le hq)
  have he (w : BWord) (hw : w ∈ A) : ones w ≤ q :=
    (ones_le_length w).trans ((hH w hw).trans hq)
  have hn (x : ResidueGroup q) : 0 ≤ refHead q A x - refHead q (complete A H) x :=
    sub_nonneg.mpr (refHead_mono ha (bPrefixFree_of_length hc) hd
      (fun _ hw => (mem_filter.mp hw).2) x)
  have hz : residueAvg q (fun x => refHead q A x - refHead q (complete A H) x) = 0 := by
    unfold refHead headLaw
    rw [residueAvg_sub, residueAvg_sum_bT_refDensity _ he,
      residueAvg_sum_bT_refDensity _ hd, prefix_cover_mass ha hH]
    exact sub_self _
  rw [residueAvg_def, mul_eq_zero] at hz
  funext x
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun y _ => hn y)).mp
    (hz.resolve_left (by positivity)) x (mem_univ _))).symm

def future (A : Finset BWord) (u : BWord) : Finset BWord :=
  if ∃ v ∈ A, v <+: u then {[]} else afterSet A u

theorem Front.future (ha : Front A k) (u : BWord) : Front (Renew.future A u) (k - ones u) := by
  unfold Renew.future
  split
  · exact root_front _
  · exact ha.residual u

theorem future_length (hH : ∀ w ∈ A, w.length ≤ H) (u : BWord) :
    ∀ v ∈ future A u, v.length ≤ H - u.length := by
  intro v hv
  unfold future at hv
  split at hv
  · rw [mem_singleton.mp hv]; simp
  · have h := hH _ (mem_afterSet.mp hv)
    rw [List.length_append] at h
    omega

theorem future_prefix (A : Finset BWord) (u w : BWord) :
    (∃ v ∈ A, v <+: u ++ w) ↔ ∃ z ∈ future A u, z <+: w := by
  unfold future
  split
  · rename_i h
    obtain ⟨v, hv, hp⟩ := h
    exact ⟨fun _ => ⟨[], mem_singleton_self _, List.nil_prefix⟩,
      fun _ => ⟨v, hv, hp.trans (List.prefix_append _ _)⟩⟩
  · rename_i h
    constructor
    · rintro ⟨v, hv, hp⟩
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append u w) with he | ⟨z, rfl⟩
      · exact (h ⟨_, hv, he⟩).elim
      obtain ⟨t, ht⟩ := hp
      rw [List.append_assoc] at ht
      exact ⟨z, mem_afterSet.mpr hv, ⟨t, List.append_cancel_left ht⟩⟩
    · rintro ⟨z, hz, t, rfl⟩
      exact ⟨u ++ z, mem_afterSet.mp hz, ⟨t, List.append_assoc _ _ _⟩⟩

open Classical in
noncomputable def live (A : Finset BWord) (B : ℝ) (H : ℕ) : Finset BWord :=
  (complete A H).filter (HeadSafe B)

open Classical in
noncomputable def lost (A : Finset BWord) (B : ℝ) (H : ℕ) : Finset BWord :=
  (complete A H).filter (fun w => ¬HeadSafe B w)

theorem live_subset (A : Finset BWord) (B : ℝ) (H : ℕ) : live A B H ⊆ safeHeads B H := by
  classical
  intro w hw
  obtain ⟨hw, hs⟩ := mem_filter.mp hw
  exact mem_safeHeads.mpr ⟨mem_allWords.mp (mem_filter.mp hw).1, hs⟩

private theorem after_lost (hu : u ∈ touch B H) (A : Finset BWord) :
    afterSet (lost A B H) u = complete (future A u) (H - u.length) := by
  classical
  obtain ⟨m, hm, hl, _, hn⟩ := mem_touch.mp hu
  ext v
  simp only [mem_afterSet, lost, mem_filter, complete, mem_allWords, List.length_append,
    future_prefix]
  have hbad : ¬HeadSafe B (u ++ v) := fun h => hn (h.prefix (List.prefix_append _ _))
  rw [and_iff_left hbad, show u.length + v.length = H ↔ v.length = H - u.length by omega]

noncomputable def part (q : ℕ) (A : Finset BWord) (u : BWord) : ResidueGroup q → ℝ :=
  bT q (q - ones u) u (refHead (q - ones u) (future A u))

noncomputable def layer (q : ℕ) (A : Finset BWord) (B : ℝ) (H : ℕ)
    (y : ResidueGroup q) : ℝ :=
  refHead q A y - ∑ u ∈ touch B H, part q A u y

theorem layer_zero (q : ℕ) (A : Finset BWord) (B : ℝ) :
    layer q A B 0 = refHead q A := by
  funext x
  simp [layer, touch]

theorem layer_eq (ha : Front A k) (hH : ∀ w ∈ A, w.length ≤ H) (hB : 1 < B) (hq : H ≤ q) :
    layer q A B H = refHead q (live A B H) := by
  classical
  have hl (w : BWord) (hw : w ∈ lost A B H) : w.length = H :=
    mem_allWords.mp (mem_filter.mp (mem_filter.mp hw).1).1
  have hc (w : BWord) (hw : w ∈ lost A B H) : ones w ≤ q :=
    (ones_le_length _).trans ((hl w hw).trans_le hq)
  have ht (w : BWord) (hw : w ∈ lost A B H) : ∃ u ∈ touch B H, u <+: w :=
    touch_cover hB (hl w hw).le (mem_filter.mp hw).2
  funext y
  have he : refHead q (lost A B H) y = ∑ u ∈ touch B H, part q A u y := by
    rw [refHead_split (touch_free _ _) hc ht]
    refine sum_congr rfl fun u hu => ?_
    have hs : H - u.length ≤ q - ones u := by have := ones_le_length u; omega
    rw [after_lost hu, refHead_complete (ha.future u).1 (future_length hH u) hs]
    rfl
  rw [layer, ← he, ← refHead_complete ha.1 hH hq, sub_eq_iff_eq_add]
  unfold live lost refHead headLaw
  exact (sum_filter_add_sum_filter_not (complete A H) (HeadSafe B) _).symm

end CollatzLocal.Narrow.Renew
end
