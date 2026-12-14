module

public import Level.Count.Header.HeaderMoment
public import Level.Count.Header.HeaderPatch

/-!
# Conditional first moments after fixing a binary prefix

A slice prescribes the residue of the numerator divided by the full
binary denominator. Prepending a zero doubles that target. Prepending a
one requires one specific residue modulo three and consumes a trit.
Each split can be discarded in favor of the parent estimate.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header
open Finset FourRoute.Harper CollatzPosDens.Level.FixedTime

def part (d r m k z : ℕ) : Finset BWord :=
  (survivors d r m).filter fun w => numerator w ≡ 2 ^ d * z [MOD 3 ^ k]

theorem mem_part {w : BWord} {d r m k z : ℕ} :
    w ∈ part d r m k z ↔ w ∈ layer d r ∧ numerator w < m ∧
      numerator w ≡ 2 ^ d * z [MOD 3 ^ k] := by
  rw [part, mem_filter, survivors, mem_filter, and_assoc]

private theorem true_case {d k z a : ℕ} (h : k = 0 ∨ 2 * z % 3 = 1)
    (ha : a ≡ 2 ^ d * ((2 * z - 1) / 3) [MOD 3 ^ (k - 1)]) :
    2 ^ d + 3 * a ≡ 2 ^ (d + 1) * z [MOD 3 ^ k] := by
  cases k with
  | zero => exact Nat.modEq_one
  | succ k =>
    rw [Nat.succ_sub_one] at ha
    have e : 1 + 3 * ((2 * z - 1) / 3) = 2 * z := by omega
    have hs : 2 ^ d + 3 * (2 ^ d * ((2 * z - 1) / 3)) = 2 ^ (d + 1) * z := by
      calc
        _ = 2 ^ d * (1 + 3 * ((2 * z - 1) / 3)) := by ring
        _ = _ := by rw [e, pow_succ, mul_assoc]
    rw [← hs, pow_succ' 3]
    exact (ha.mul_left' _).add_left _

theorem branch_count (d r m k z : ℕ) :
    (part d (r + 1) m k (2 * z)).card +
      (if k = 0 ∨ 2 * z % 3 = 1 then
        (part d r ((m + 2 - 2 ^ d) / 3) (k - 1) ((2 * z - 1) / 3)).card
      else 0) ≤ (part (d + 1) (r + 1) m k z).card := by
  let A := part d (r + 1) m k (2 * z)
  let B := part d r ((m + 2 - 2 ^ d) / 3) (k - 1) ((2 * z - 1) / 3)
  let V : Finset BWord := if k = 0 ∨ 2 * z % 3 = 1 then B else ∅
  have hs : A.image (List.cons false) ∪ V.image (List.cons true) ⊆
      part (d + 1) (r + 1) m k z := by
    intro w hw
    rw [mem_part, split_layer]
    rcases mem_union.mp hw with ha | hb
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
      obtain ⟨hu, hn, he⟩ := mem_part.mp hv
      refine ⟨mem_union_left _ (mem_image_of_mem _ hu), hn, ?_⟩
      rw [numerator, pow_succ, mul_assoc]
      exact he
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      unfold V at hv
      split at hv
      · rename_i h
        obtain ⟨hu, hn, he⟩ := mem_part.mp hv
        refine ⟨mem_union_right _ (mem_image_of_mem _ hu), ?_⟩
        rw [numerator, (mem_layer.mp hu).1]
        exact ⟨by omega, true_case h he⟩
      · exact (notMem_empty _ hv).elim
  have hc := card_le_card hs
  rw [card_union_of_disjoint (disjoint_heads _ _), card_image_of_injective _ (cons_inj _),
    card_image_of_injective _ (cons_inj _)] at hc
  unfold V at hc
  split <;> rename_i h <;> simpa only [h, if_true, if_false, card_empty] using hc

def tip (d m k c b : ℕ) := if m = 0 ∨ k ≠ 0 then 0 else c - (2 ^ d * b) / m

def descend : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, d, _, m, k, _, c, b => tip d m k c b
  | t + 1, d, r, m, k, z, c, b =>
      if m = 0 ∨ t + 1 < k then 0 else
      let q := c * r / d
      let v := (b - q) / 2
      max (tip d m k c b)
        (descend t (d - 1) r m k (2 * z) (c - q) (v + q) +
          if k = 0 ∨ 2 * z % 3 = 1 then
            descend t (d - 1) (r - 1) ((m + 2 - 2 ^ (d - 1)) / 3)
              (k - 1) ((2 * z - 1) / 3) q v
          else 0)

theorem tip_le (d r m k z : ℕ) :
    tip d m k (d.choose r) (ball d r) ≤ (part d r m k z).card := by
  unfold tip
  split
  · exact Nat.zero_le _
  · have h : k = 0 := by omega
    subst k
    have hs : survivors d r m ⊆ part d r m 0 z := by
      intro w hw
      exact mem_filter.mpr ⟨hw, Nat.modEq_one⟩
    exact (survivors_moment (by omega)).trans (card_le_card hs)

theorem descend_le {t d r : ℕ} (hd : t ≤ d) (hr : t ≤ r) (m k z : ℕ) :
    descend t d r m k z (d.choose r) (ball d r) ≤ (part d r m k z).card := by
  induction t generalizing d r m k z with
  | zero => exact tip_le ..
  | succ t ih =>
    obtain _ | d := d
    · omega
    obtain _ | r := r
    · omega
    have eq : (d + 1).choose (r + 1) * (r + 1) / (d + 1) = d.choose r := by
      rw [← Nat.add_one_mul_choose_eq, Nat.mul_div_cancel_left _ (Nat.succ_pos d)]
    have ec : (d + 1).choose (r + 1) - d.choose r = d.choose (r + 1) := by
      rw [Nat.choose_succ_succ', Nat.add_sub_cancel_left]
    have eb : (ball (d + 1) (r + 1) - d.choose r) / 2 = ball d r := by
      rw [ball_succ, ball_next]
      omega
    rw [descend]
    split
    · exact Nat.zero_le _
    dsimp only
    refine max_le (tip_le ..) ?_
    rw [eq, ec, eb, ← ball_next, Nat.add_sub_cancel, Nat.add_sub_cancel]
    refine le_trans ?_ (branch_count d r m k z)
    refine Nat.add_le_add (ih (by omega) (by omega) _ _ _) ?_
    split
    · exact ih (by omega) (by omega) _ _ _
    · exact Nat.zero_le _

def row (d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 =>
    let a := row d i
    (a.1 + a.2, a.2 * (d - i) / (i + 1))

theorem row_eq (d i : ℕ) : row d i = (ball d i, d.choose i) := by
  induction i with
  | zero => simp [row]
  | succ i ih =>
    rw [row, ih, ball_next]
    simp only [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i)]

def test (t d r m k z n : ℕ) : Bool :=
  let a := row d r
  decide (t ≤ d ∧ t ≤ r ∧ n ≤ descend t d r m k z a.2 a.1)

theorem count_of_test (t : ℕ) {d r m k z n : ℕ} (h : test t d r m k z n = true) :
    n ≤ (part d r m k z).card := by
  simp only [test, row_eq, decide_eq_true_eq] at h
  exact h.2.2.trans (descend_le h.1 h.2.1 _ _ _)

theorem combine_counts {d r m k z u v n : ℕ}
    (a : u ≤ (part d (r + 1) m k (2 * z)).card)
    (b : v ≤ (part d r ((m + 2 - 2 ^ d) / 3) (k - 1) ((2 * z - 1) / 3)).card)
    (hn : n ≤ u + if k = 0 ∨ 2 * z % 3 = 1 then v else 0) :
    n ≤ (part (d + 1) (r + 1) m k z).card := by
  refine (hn.trans (Nat.add_le_add a ?_)).trans (branch_count d r m k z)
  split
  · exact b
  · exact Nat.zero_le _

theorem patch_of_count {d r k h z n : ℕ}
    (a : n ≤ (part d r (3 ^ (k + h)) k z).card) :
    Patch d r k h n := by
  let A := part d r (3 ^ (k + h)) k z
  let f (w : BWord) := numerator w / 3 ^ k
  let t := 2 ^ d * z % 3 ^ k
  have hv (w : BWord) (hw : w ∈ A) : numerator w = t + 3 ^ k * f w := by
    have he : numerator w % 3 ^ k = t := (mem_part.mp hw).2.2
    unfold f
    rw [← he, Nat.mod_add_div]
  have hi : Set.InjOn f ↑A := by
    intro u hu v huv e
    have h₁ := mem_layer.mp (mem_part.mp hu).1
    have h₂ := mem_layer.mp (mem_part.mp huv).1
    have he := calc
      numerator u = t + 3 ^ k * f u := hv u hu
      _ = numerator v := by rw [e, ← hv v huv]
    rw [as_class, as_class] at he
    exact FourRoute.classNum_inj (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm) he
  refine ⟨t, A.image f, by rw [card_image_of_injOn hi]; exact a, ?_⟩
  intro x hx
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
  obtain ⟨hm, hl, _⟩ := mem_part.mp hw
  refine ⟨?_, w, (mem_layer.mp hm).1, (mem_layer.mp hm).2, ?_⟩
  · rw [pow_add, mul_comm] at hl
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ k)).mpr hl
  · rw [← hv w hw]

theorem Support.pad {D C R p n : ℕ} (h : Support D R p n) (hc : D ≤ C) :
    Support C R p n := by
  intro i hi
  obtain ⟨B, hb, hs⟩ := h i hi
  exact ⟨B, hb, fun b hm => ⟨(hs b hm).1, (hs b hm).2.1, (hs b hm).2.2.pad hc⟩⟩

end CollatzLocal.Fold.Header
end
