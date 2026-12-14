module

public import Level.Five.Family
public import Level.FixedTime.Terminal

/-!
# Restricting a forecast to its first crossing

A forecast through q further odd steps charges a binary prefix v by its
ordinary weight times the continuation density at the remaining depth.
Stationarity bounds any prefix-free family of extensions by this charge.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Mid

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {t q h D k : ℕ} {u v w : BWord} {ℓ : ℝ} {W : Finset BWord}

noncomputable def credit (t q : ℕ) (u : BWord) : ℝ :=
  rawTerm t u * refDensity q ((bsrc u t).num : ResidueGroup q)

theorem credit_nonneg (t q : ℕ) (u : BWord) : 0 ≤ credit t q u :=
  mul_nonneg (rawTerm_nonneg _ _) (refDensity_nonneg _ _)

/-- Evaluating the transfer at the integer source of the parent. -/
theorem transfer_raw (hv : k + ones v ≤ q) (g : ResidueGroup k → ℝ) :
    rawTerm t (u ++ v) * g ((bsrc (u ++ v) t).num : ResidueGroup k) =
      rawTerm t u * bT q k v g ((bsrc u t).num : ResidueGroup q) := by
  rw [rawTerm_append, bsrc_append, bT_intCast hv]
  by_cases hu : BValid (t : ℚ) u
  · rw [show ((bsrc u t).num : ℚ) = bsrc u t from (Rat.den_eq_one_iff _).mp hu, mul_assoc]
    simp only [rawTerm, ite_mul, zero_mul]
  · simp [rawTerm, hu]

theorem extensions_le (hp : BPrefixFree W) (hc : ∀ v ∈ W, ones v ≤ q) :
    (∑ v ∈ W, credit t (q - ones v) (u ++ v)) ≤ credit t q u := by
  unfold credit
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bT_refDensity_le hp hc _)
    (rawTerm_nonneg _ _))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun v hv =>
    transfer_raw (by have := hc v hv; omega) _)

/-- A final one makes a fixed-count family prefix-free. -/
theorem end_unique (hp : w <+: v) (hc : ones v ≤ ones w)
    (he : v.getLast? = some true) : w = v := by
  obtain ⟨a, rfl⟩ := hp
  by_cases ha : a = []
  · simp [ha]
  rw [List.getLast?_append_of_ne_nil w ha] at he
  obtain ⟨z, rfl⟩ := List.getLast?_eq_some_iff.mp he
  rw [ones_append, ones_append, show ones [true] = 1 by rfl] at hc
  omega

theorem end_free (hf : ∀ v ∈ W, ones v = h ∧ v.getLast? = some true) :
    BPrefixFree W := by
  intro w hw v hv hp
  exact end_unique hp (by rw [(hf _ hw).1, (hf _ hv).1]) (hf _ hv).2

private theorem branch_le (hW : BPrefixFree W)
    (hc : ∀ v ∈ W, ones v ≤ q) :
    (∑ v ∈ W with w <+: v, credit t (q - ones v) (u ++ v)) ≤
      credit t (q - ones w) (u ++ w) := by
  let X := W.filter fun v => w <+: v
  let A := X.image (List.drop w.length)
  have hx {v : BWord} (hv : v ∈ X) : w ++ v.drop w.length = v := by
    obtain ⟨a,rfl⟩ := (mem_filter.mp hv).2
    simp
  have ha (v : BWord) (hv : v ∈ A) : w ++ v ∈ W := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    rw [hx hz]
    exact (mem_filter.mp hz).1
  have hp : BPrefixFree A := by
    rintro a h₁ b h₂ ⟨c, rfl⟩
    have he := hW _ (ha a h₁) _ (ha _ h₂) ⟨c, by simp⟩
    exact List.append_cancel_left he
  have hl (v : BWord) (hv : v ∈ A) : ones v ≤ q - ones w := by
    have := hc _ (ha v hv)
    rw [ones_append] at this
    omega
  have hi : Set.InjOn (List.drop w.length) (X : Set BWord) := by
    intro a ha b hb he
    exact (hx ha).symm.trans ((congrArg (w ++ ·) he).trans (hx hb))
  refine le_trans ?_ (extensions_le hp hl)
  unfold A
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun v hv => ?_)
  have he := hx hv
  have hd := congrArg ones he
  rw [ones_append] at hd
  rw [List.append_assoc, he, Nat.sub_sub, hd]

/- Independent of the parent word once its duration and odd count are fixed.
A passage at the last available letter is admitted only as an overshoot. -/
open Classical in
noncomputable def tips (ℓ : ℝ) (D h q : ℕ) : Finset BWord :=
  (wordsUpTo D).filter fun w => IsFP ℓ w ∧ ones w ≤ h ∧
    (ones w < q ∨ 64 < ovs w ℓ)

theorem mem_tips : w ∈ tips ℓ D h q ↔ w.length ≤ D ∧ IsFP ℓ w ∧ ones w ≤ h ∧
    (ones w < q ∨ 64 < ovs w ℓ) := by
  simp only [tips, mem_filter, mem_wordsUpTo]

theorem tips_free (ℓ : ℝ) (D h q : ℕ) : BPrefixFree (tips ℓ D h q) :=
  bPrefixFree_of_isFP fun _ hw => (mem_tips.mp hw).2.1

private theorem tip_exists (hh : h ≤ q) (hD : v.length ≤ D)
    (hc : ones v = h) (hl : v.getLast? = some true) (hy : ℓ ≤ Yv v)
    (hend : h < q ∨ 64 < ovs v ℓ) : ∃ w ∈ tips ℓ D h q, w <+: v := by
  have hex : ∃ w, w <+: v ∧ IsFP ℓ w := by
    by_contra! bad
    have hn : v ≠ [] := by rintro rfl; simp at hl
    have hbit : v.getD (v.length-1) false = true := by
      rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hl]
      rfl
    have := Yv_take_lt_of_noFP v bad _ (List.length_pos_iff.mpr hn) le_rfl hbit
    rw [List.take_length] at this
    exact (not_lt_of_ge hy) this
  obtain ⟨w,hp,hw⟩ := hex
  have hw' : ones w ≤ h := by
    obtain ⟨a, rfl⟩ := hp
    rw [ones_append] at hc
    omega
  refine ⟨w, mem_tips.mpr ⟨hp.length_le.trans hD,hw,hw',?_⟩,hp⟩
  rcases lt_or_ge (ones w) q with hq|hq
  · exact .inl hq
  rw [end_unique hp (by omega) hl]
  exact .inr (hend.resolve_left (by omega))

open Classical in
theorem crossing_le (hh : h ≤ q)
    (hf : ∀ v ∈ W, v.length ≤ D ∧ ones v = h ∧ v.getLast? = some true ∧ ℓ ≤ Yv v ∧
      (h < q ∨ 64 < ovs v ℓ)) :
    (∑ v ∈ W, credit t (q-h) (u ++ v)) ≤
      ∑ w ∈ tips ℓ D h q, credit t (q - ones w) (u ++ w) := by
  have hp : BPrefixFree W := end_free (h := h) fun v hv =>
    ⟨(hf v hv).2.1, (hf v hv).2.2.1⟩
  have hc (v : BWord) (hv : v ∈ W) : ones v ≤ q := (hf v hv).2.1.trans_le hh
  calc
    _ ≤ ∑ v ∈ W, ∑ w ∈ tips ℓ D h q,
        if w <+: v then credit t (q - ones v) (u ++ v) else 0 := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hD,hv',hl,hy,he⟩ := hf v hv
      obtain ⟨w,hw,hw'⟩ := tip_exists hh hD hv' hl hy he
      refine le_trans ?_ (single_le_sum (f := fun w : BWord =>
        if w <+: v then credit t (q - ones v) (u ++ v) else 0)
          (fun _ _ => by
            split
            · exact credit_nonneg _ _ _
            exact le_rfl) hw)
      rw [ite_eq_left hw', hv']
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun w hw => ?_
      rw [← sum_filter]
      exact branch_le hp hc

end CollatzLocal.Narrow.Mid
end
