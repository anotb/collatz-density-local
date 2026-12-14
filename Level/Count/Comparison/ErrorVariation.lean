module

public import Level.Count.Comparison.ErrorResidual
public import Level.Count.Comparison.ErrorProject

/-!
# Renewal for events revealed by a specified number of ones

Condition on the first bit. A one reduces both conductors and the
number of ones still available to reveal an event. A zero leaves the
conductors unchanged and shortens every stopping prefix. On the full
reference law this last term is half the unknown bound itself.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {m n q s k : ℕ} {A : Finset BWord} {b : ℝ}

def Front (A : Finset BWord) (k : ℕ) : Prop :=
  BPrefixFree A ∧ ∀ w ∈ A, ones w ≤ k ∧ (w = [] ∨ w.getLast? = some true)

theorem root_front (k : ℕ) : Front {[]} k := by
  simp [Front, BPrefixFree]

theorem root_ref (q : ℕ) : refHead q {[]} = refDensity q := by
  funext y
  rw [refHead, headLaw, sum_singleton, ones_nil, Nat.sub_zero, bT_nil_self]

theorem Front.mono (ha : Front A k) (hk : k ≤ s) : Front A s :=
  ⟨ha.1, fun _ hw => ⟨(ha.2 _ hw).1.trans hk, (ha.2 _ hw).2⟩⟩

theorem Front.residual (ha : Front A k) (u : BWord) : Front (afterSet A u) (k - ones u) := by
  refine ⟨afterSet_free ha.1 u, fun w hw => ?_⟩
  obtain ⟨hc, ho⟩ := ha.2 _ (mem_afterSet.mp hw)
  rw [ones_append] at hc
  refine ⟨by omega, or_iff_not_imp_left.mpr fun hn => ?_⟩
  rcases ho with he | he
  · exact (hn (List.append_eq_nil_iff.mp he).2).elim
  rwa [List.getLast?_append_of_ne_nil u hn] at he

theorem variation_add (m n : ℕ) (f g : ResidueGroup q → ℝ) :
    projectionVariation m n (fun y => f y + g y) ≤ projectionVariation m n f + projectionVariation m n g := by
  rw [projectionVariation, detail_add, projectionVariation, projectionVariation, ← add_div, ← residueAvg_add]
  exact div_le_div_of_nonneg_right (residueAvg_mono (fun _ => abs_add_le _ _)) (by norm_num)

theorem variation_sum {ι : Type*} (m n : ℕ) (D : Finset ι) (f : ι → ResidueGroup q → ℝ) :
    projectionVariation m n (fun y => ∑ i ∈ D, f i y) ≤ ∑ i ∈ D, projectionVariation m n (f i) := by
  unfold projectionVariation
  rw [detail_sum, ← sum_div, ← residueAvg_sum]
  exact div_le_div_of_nonneg_right (residueAvg_mono (fun _ => abs_sum_le_sum_abs _ _)) (by norm_num)

theorem variation_join (m n s : ℕ) (f : ResidueGroup q → ℝ) :
    projectionVariation m s f ≤ projectionVariation m n f + projectionVariation n s f := by
  rw [projectionVariation, ← detail_telescope m n s, projectionVariation, projectionVariation, ← add_div, ← residueAvg_add]
  exact div_le_div_of_nonneg_right (residueAvg_mono (fun _ => abs_add_le _ _)) (by norm_num)

theorem variation_short (hm : m ≤ n) (hn : n ≤ s) (f : ResidueGroup q → ℝ) :
    projectionVariation m n f ≤ projectionVariation m s f := by
  have h := residueAvg_abs_proj_le n (detail m s f)
  rw [proj_detail, min_eq_right hm, min_eq_left hn] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem variation_le_mass (m n : ℕ) {f : ResidueGroup q → ℝ} (hf : ∀ x, 0 ≤ f x) :
    projectionVariation m n f ≤ residueAvg q f := by
  have h := residueAvg_abs_detail_le m n f
  simp only [abs_of_nonneg (hf _)] at h
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (h.trans_eq (mul_comm _ _))

theorem refHead_nonneg (q : ℕ) (A : Finset BWord) (x : ResidueGroup q) : 0 ≤ refHead q A x :=
  sum_nonneg fun _ _ => bT_nonneg (fun _ => refDensity_nonneg _ _) _

theorem variation_one (m n : ℕ) (ha : Front A k) (hk : k ≤ q) :
    projectionVariation m n (refHead q A) ≤ 1 := by
  have hq (w : BWord) (hw : w ∈ A) : ones w ≤ q := (ha.2 w hw).1.trans hk
  exact (variation_le_mass m n (refHead_nonneg q A)).trans
    ((residueAvg_sum_bT_refDensity A hq).trans_le (bmass_le_one ha.1))

private theorem bits (ha : Front A k) (hk : k ≤ q) (h : [] ∉ A) :
    refHead q A = fun x =>
      bT q (q - 1) [true] (refHead (q - 1) (afterSet A [true])) x +
      bT q q [false] (refHead q (afterSet A [false])) x := by
  have hp : BPrefixFree {[true], [false]} := by
    apply bPrefixFree_of_length (n := 1)
    simp
  have he (w : BWord) (hw : w ∈ A) : ∃ u ∈ ({[true], [false]} : Finset BWord), u <+: w := by
    cases w with
    | nil => exact (h hw).elim
    | cons z v =>
      refine ⟨[z], ?_, ⟨v, rfl⟩⟩
      cases z <;> simp
  funext x
  rw [refHead_split hp (fun w hw => (ha.2 w hw).1.trans hk) he,
    sum_insert (by simp), sum_singleton, show ones [true] = 1 by rfl,
    show ones [false] = 0 by rfl, Nat.sub_zero]

/-- The extra ambient trits permit every binary head in the numerical
renewal grid, including heads whose count exceeds the band endpoint. -/
def Holds (m : ℕ) (b : ℝ) : Prop :=
  ∀ q : ℕ, m + 2500 ≤ q → ∀ A : Finset BWord, Front A (67 * m / 100) →
    projectionVariation m (m + 320) (refHead q A) ≤ b

private theorem bit_step (hq : m + 1 + 2500 ≤ q)
    (f : ResidueGroup (q - 1) → ℝ) (g : ResidueGroup q → ℝ) :
    projectionVariation (m + 1) (m + 1 + 320) (fun x => bT q (q - 1) [true] f x + bT q q [false] g x) ≤
      2⁻¹ * projectionVariation m (m + 320) f + 2⁻¹ * projectionVariation (m + 1) (m + 1 + 320) g := by
  refine (variation_add _ _ _ _).trans_eq ?_
  have ht := variation_prefix (u := [true]) (q := q) (m := m + 1) (n := m + 1 + 320)
    (by change 1 ≤ _; omega) (by omega) (by omega) f
  have hf := variation_prefix (u := [false]) (q := q) (m := m + 1) (n := m + 1 + 320)
    (by change 0 ≤ _; omega) (by omega) (by omega) g
  simp only [show ones [true] = 1 by rfl, show ones [false] = 0 by rfl,
    List.length_singleton, pow_one, Nat.sub_zero, Nat.add_sub_cancel,
    show m + 1 + 320 - 1 = m + 320 by omega] at ht hf
  exact congrArg₂ (· + ·) ht hf

theorem Holds.succ (h : Holds m b) : Holds (m + 1) b := by
  intro q hq A ha
  have hroot : projectionVariation (m + 1) (m + 1 + 320) (refDensity q) ≤ b := by
    have hh := h (q - 1) (by omega) _ (root_front _)
    rw [root_ref] at hh
    have he := bit_step hq (refDensity (q - 1)) (refDensity q)
    have hr : refDensity q = fun x => bT q (q - 1) [true] (refDensity (q - 1)) x +
        bT q q [false] (refDensity q) x := funext (refDensity_eq_binary (by omega))
    rw [← hr] at he
    linarith only [he, hh]
  suffices aux : ∀ N : ℕ, ∀ D : Finset BWord, Front D (67 * (m + 1) / 100) →
      (∀ v ∈ D, v.length ≤ N) → projectionVariation (m + 1) (m + 1 + 320) (refHead q D) ≤ b from
    aux (A.sup List.length) A ha (fun _ hu => le_sup hu)
  intro N
  induction N with
  | zero =>
    intro D hd hl
    by_cases he : [] ∈ D
    · rw [eq_singleton_nil_of_mem hd.1 he, root_ref]
      exact hroot
    have hz : D = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun v hv => he ?_
      have hw := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hl v hv))
      rwa [hw] at hv
    have h₀ := h (q - 1) (by omega) ∅ (by simp [Front, BPrefixFree])
    rw [hz]
    have heq (t : ℕ) : refHead t ∅ = fun _ => 0 := by
      funext x
      simp [refHead, headLaw]
    simpa only [projectionVariation, heq, detail, proj_const, sub_self, abs_zero, residueAvg_const,
      zero_div] using h₀
  | succ N ih =>
    intro D hd hl
    by_cases he : [] ∈ D
    · rw [eq_singleton_nil_of_mem hd.1 he, root_ref]
      exact hroot
    rw [bits hd (by omega) he]
    refine (bit_step hq _ _).trans ?_
    have ht := h (q - 1) (by omega) _ ((hd.residual [true]).mono
      (by change 67 * (m + 1) / 100 - 1 ≤ _; omega))
    have hf := ih _ ((hd.residual [false]).mono (Nat.sub_le _ _)) (by
      intro w hw
      have hh := hl _ (mem_afterSet.mp hw)
      rw [List.length_append, List.length_singleton] at hh
      omega)
    linarith only [ht, hf]

theorem Holds.later (h : Holds m b) (hs : m ≤ s) : Holds s b := by
  induction s, hs using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ

theorem Holds.span (h : Holds m b) (hb : 0 ≤ b) (hm : m ≤ n) (hq : n + 2500 ≤ q)
    (ha : Front A (67 * m / 100)) (r : ℕ) (hr : n ≤ m + 320 * r) :
    projectionVariation m n (refHead q A) ≤ r * b := by
  induction r generalizing m with
  | zero =>
    have he : n = m := by omega
    simp [he, projectionVariation]
  | succ r ih =>
    have hs := h q (by omega) A ha
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    by_cases hn : n ≤ m + 320
    · exact (variation_short hm hn _).trans
        (hs.trans (le_add_of_nonneg_right (by positivity)))
    exact (variation_join _ _ _ _).trans (add_le_add hs
      (ih (h.later (Nat.le_add_right _ 320)) (by omega) (ha.mono (by omega)) (by omega)))

end CollatzLocal.Narrow.Renew
end
