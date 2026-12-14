module

public import Level.Five.VisitTailFair

/-!
# Releasing old restrictions for a new endpoint window

Read all stopped families as events in the same finite binary stream.
Any stream covered by the old family that passes the new clock test is
covered by the new family. The two omitted probabilities only involve
counts at the two boundary times.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens.Level.FixedTime Five

variable {A B : Finset BWord} {S L U N h : ℕ} {w : BWord}

theorem prefix_cover_mass (hA : BPrefixFree A) (hN : ∀ w ∈ A, w.length ≤ N) :
    bmass A = bmass ((allWords N).filter (fun w => ∃ v ∈ A, v <+: w)) := by
  rw [bmass_eq_card_ext hA hN, bmass, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun w hw => ?_
  rw [mem_allWords.mp (mem_filter.mp hw).1]

private theorem endpoint_prefix (hh : 0 < h) (hw : h ≤ ones w) :
    ∃ v : BWord, v <+: w ∧ ones v = h ∧ v.getLast? = some true := by
  induction w using List.reverseRecOn with
  | nil => simp only [ones_nil] at hw; omega
  | append_singleton v b ih =>
    by_cases he : h ≤ ones v
    · obtain ⟨u, hu, ho, hl⟩ := ih he
      exact ⟨u, hu.trans (List.prefix_append _ _), ho, hl⟩
    cases b
    · rw [ones_append, show ones [false] = 0 by rfl] at hw
      omega
    rw [ones_append, show ones [true] = 1 by rfl] at hw
    refine ⟨v ++ [true], List.prefix_rfl, ?_, List.getLast?_eq_some_iff.mpr ⟨v,rfl⟩⟩
    rw [ones_append, show ones [true] = 1 by rfl]
    omega

private theorem endpoint_covered (hh : 0 < h) (hs : S ≤ U)
    (ho : ∀ u ∈ A, ones u < h)
    (hb : ∀ u ∈ A, ∀ v : BWord, ones (u ++ v) = h → v.getLast? = some true →
      S + (u ++ v).length ∈ Icc L U → u ++ v ∈ B)
    (ha : ∃ u ∈ A, u <+: w)
    (hu : h ≤ ones (w.take (U-S))) (hl : ones (w.take (L-S-1)) < h) :
    ∃ v ∈ B, v <+: w := by
  obtain ⟨u, huA, huw⟩ := ha
  obtain ⟨v, hv, he, ht⟩ := endpoint_prefix hh hu
  have hvw := hv.trans (List.take_prefix _ w)
  have hhi : v.length ≤ U-S := by
    have h := hv.length_le
    rw [List.length_take] at h
    omega
  have hlo : L ≤ S + v.length := by
    by_contra! h
    have hsmall : v.length ≤ L-S-1 := by omega
    obtain ⟨z, rfl⟩ := hvw
    rw [List.take_append, List.take_of_length_le hsmall, ones_append, he] at hl
    omega
  have ht' := ho u huA
  rcases List.prefix_or_prefix_of_prefix huw hvw with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have hn : z ≠ [] := by
      rintro rfl
      simp at he
      omega
    rw [List.getLast?_append_of_ne_nil u hn] at ht
    exact ⟨u ++ z, hb u huA z he ht (mem_Icc.mpr ⟨hlo, by omega⟩), hvw⟩
  · rw [ones_append, he] at ht'
    omega

theorem endpoint_loss (hh : 0 < h) (hs : S ≤ U) (hA : BPrefixFree A) (hB : BPrefixFree B)
    (ho : ∀ u ∈ A, ones u < h)
    (hb : ∀ u ∈ A, ∀ v : BWord, ones (u ++ v) = h → v.getLast? = some true →
      S + (u ++ v).length ∈ Icc L U → u ++ v ∈ B) :
    bmass A - bmass B ≤ bmass ((allWords (U-S)).filter (fun w => ones w < h)) +
      bmass ((allWords (L-S-1)).filter (fun w => h ≤ ones w)) := by
  let T := A.sup List.length + B.sup List.length + U + L
  have ha (u : BWord) (hu : u ∈ A) : u.length ≤ T := by
    have hu' : u.length ≤ A.sup List.length := le_sup hu
    unfold T
    omega
  have hc (u : BWord) (hu : u ∈ B) : u.length ≤ T := by
    have hu' : u.length ≤ B.sup List.length := le_sup hu
    unfold T
    omega
  rw [prefix_cover_mass hA ha, prefix_cover_mass hB hc,
    ← fair_take_mass (show U-S ≤ T by unfold T; omega) (fun w => ones w < h),
    ← fair_take_mass (show L-S-1 ≤ T by unfold T; omega) (fun w => h ≤ ones w)]
  simp only [bmass, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun w _ => ?_
  have hp : 0 ≤ ((2 : ℝ) ^ w.length)⁻¹ := by positivity
  by_cases hw : ∃ u ∈ A, u <+: w
  · rw [ite_eq_left hw]
    by_cases h₁ : ones (w.take (U-S)) < h
    · rw [ite_eq_left h₁]
      exact (sub_le_self _ (by split <;> positivity)).trans (le_add_of_nonneg_right
        (by split <;> positivity))
    rw [ite_eq_right h₁, zero_add]
    by_cases h₂ : h ≤ ones (w.take (L-S-1))
    · rw [ite_eq_left h₂]
      exact sub_le_self _ (by split <;> positivity)
    rw [ite_eq_right h₂, ite_eq_left (endpoint_covered hh hs ho hb hw (le_of_not_gt h₁)
      (lt_of_not_ge h₂)), sub_self]
  · rw [ite_eq_right hw]
    exact (sub_nonpos.mpr (by split <;> positivity)).trans
      (add_nonneg (by split <;> positivity) (by split <;> positivity))

end CollatzLocal.Narrow
end
