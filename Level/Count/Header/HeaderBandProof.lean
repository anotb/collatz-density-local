module

public import Level.Count.Header.HeaderBandCode
public import Level.Count.Header.HeaderPrefix

/-!
# Soundness of a binary tree for a shifted numerator interval

After the chosen prefix, the full numerator is P + W * H, where H is
the numerator of the unread bits. A terminal node counts a lower tail
only once P has reached the interval and already fixes the low residue.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header.Band
open Finset FourRoute.Harper CollatzPosDens.Level.FixedTime

def region (A B M X d r P W : ℕ) : Finset BWord :=
  (layer d r).filter fun w =>
    A ≤ P + W * numerator w ∧ P + W * numerator w < B ∧
      (P + W * numerator w) % M = X

variable {A B M X d r P W n : ℕ}

theorem mem_region {w : BWord} :
    w ∈ region A B M X d r P W ↔ w ∈ layer d r ∧
      A ≤ P + W * numerator w ∧ P + W * numerator w < B ∧
      (P + W * numerator w) % M = X := mem_filter

private theorem tip_le (hw : 0 < W) :
    tip A B M X d P W (d.choose r) (ball d r) ≤ (region A B M X d r P W).card := by
  unfold tip
  split
  · rename_i h
    obtain ⟨ha, hb, hm, hx⟩ := h
    apply (survivors_moment (d := d) (r := r)
      (m := (B - 1 - P) / W + 1) (Nat.succ_pos _)).trans
    apply card_le_card
    intro w hh
    obtain ⟨hl, hn⟩ := mem_filter.mp hh
    have hv := (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ hn)
    rw [Nat.mul_comm] at hv
    refine mem_region.mpr ⟨hl, by omega, by omega, ?_⟩
    have hm' : M ∣ W * numerator w := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hm) _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hm', add_zero, Nat.mod_mod, hx]
  · exact Nat.zero_le _

private theorem split_le :
    (region A B M X d (r + 1) P W).card +
    (region A B M X d r (P + W * 2 ^ d) (3 * W)).card ≤
    (region A B M X (d + 1) (r + 1) P W).card := by
  let L := region A B M X d (r + 1) P W
  let R := region A B M X d r (P + W * 2 ^ d) (3 * W)
  have hs : L.image (List.cons false) ∪ R.image (List.cons true) ⊆
      region A B M X (d + 1) (r + 1) P W := by
    intro w hw
    rw [mem_region, split_layer]
    rcases mem_union.mp hw with ha | hb
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
      obtain ⟨hu, hn⟩ := mem_region.mp hv
      exact ⟨mem_union_left _ (mem_image_of_mem _ hu), hn⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      obtain ⟨hu, hn⟩ := mem_region.mp hv
      refine ⟨mem_union_right _ (mem_image_of_mem _ hu), ?_⟩
      rw [numerator, (mem_layer.mp hu).1, show P + W * (2 ^ d + 3 * numerator v) =
        P + W * 2 ^ d + 3 * W * numerator v by ring]
      exact hn
  have hc := card_le_card hs
  rw [card_union_of_disjoint (disjoint_heads _ _), card_image_of_injective _ (cons_inj _),
    card_image_of_injective _ (cons_inj _)] at hc
  exact hc

private theorem descend_le {t : ℕ} (hd : t ≤ d) (hr : t ≤ r) (hw : 0 < W) (s : ℕ) :
    descend A B M X t d r P W (d.choose r) (ball d r) s ≤
      (region A B M X d r P W).card := by
  induction t generalizing d r P W s with
  | zero =>
    rw [descend]
    split
    · exact tip_le hw
    · exact Nat.zero_le _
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
    dsimp only
    split
    · exact Nat.zero_le _
    split
    · exact tip_le hw
    rw [eq, ec, eb, ← ball_next, Nat.add_sub_cancel, Nat.add_sub_cancel]
    refine le_trans ?_ split_le
    exact Nat.add_le_add (ih (by omega) (by omega) hw _)
      (ih (by omega) (by omega) (by positivity) _)

private theorem coeff_eq (d i : ℕ) : coeff d i = (ball d i, d.choose i) := by
  induction i with
  | zero => simp [coeff]
  | succ i ih =>
    rw [coeff, ih, ball_next]
    simp only [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i)]

theorem Checked.sound (h : Checked A B M X d r P W n) (hw : 0 < W) :
    n ≤ (region A B M X d r P W).card := by
  induction h with
  | empty => exact Nat.zero_le _
  | leaf t s ok =>
    simp only [test, coeff_eq, decide_eq_true_eq] at ok
    exact ok.2.2.trans (descend_le ok.1 ok.2.1 hw s)
  | join u v _ _ ih₀ ih₁ =>
    exact (Nat.add_le_add (ih₀ hw) (ih₁ (by positivity))).trans split_le

end CollatzLocal.Fold.Header.Band
end
