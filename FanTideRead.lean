module
public import FanTideReadTree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Five recovered trits suffice for the adaptive forward decoder.
When fewer remain, one mask word determines at most one member of the row. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Read
open Finset Prefix Predict
set_option maxHeartbeats 1400000

private theorem word_count (t : ℕ) : (words t).card ≤ 2^t := by
  induction t with
  | zero => simp [words]
  | succ t ih =>
    rw [words,pow_succ,Nat.mul_two]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans ih) (card_image_le.trans ih))

variable {l t k j Z : ℕ} {A : Finset ℕ} {S : Finset Item}

private theorem high (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (hk : ¬ k+5 ≤ l)
    (h : ∀ a ∈ S, a.1 ∈ A ∧ sound t a ∧ rank a.2 = k ∧
        turns l t a = j ∧ spot l t a = Z) :
    (∑ a ∈ S, decode l t A a) ≤ 1 := by
  have eqn (a : Item) (ha : a ∈ S) :
      code l t a.1 + j*3^l = Z + num a.2 := by
    obtain ⟨_,hs,_,hj,hz⟩ := h a ha
    rw [← hj,← hz]
    exact spot_eq hs
  have hc : S.card ≤ (words t).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro a ha
      exact (mem_words _ _).mpr (h a ha).2.1.2
    · intro a ha b hb he
      change a.2 = b.2 at he
      have hq := eqn a ha
      rw [he,← eqn b hb] at hq
      exact Prod.ext (inj _ (h a ha).1 _ (h b hb).1 (Nat.add_right_cancel hq)) he
  have hd (a : Item) (ha : a ∈ S) : decode l t A a = 1 / 2^t :=
    decode_high A (by rw [(h a ha).2.2.1]; exact hk)
  rw [sum_congr rfl hd,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_one_of_le₀ (by exact_mod_cast hc.trans (word_count t)) (by positivity)

private theorem low (unit : ∀ x ∈ A, x%3 ≠ 0)
    (hk : k+5 ≤ l)
    (h : ∀ a ∈ S, a.1 ∈ A ∧ sound t a ∧ rank a.2 = k ∧
        turns l t a = j ∧ spot l t a = Z) :
    (∑ a ∈ S, decode l t A a) ≤ 1 := by
  have hs : ∀ a ∈ S, Slice A (code l t) 0 t k Z (j*3^l) (Z/3^k) a := by
    intro a ha
    obtain ⟨hx,hw,hr,hj,hz⟩ := h a ha
    refine ⟨⟨hx,hw.2,hr,?_⟩,unit _ hx,hw.1,?_⟩
    · rw [← hj,← hz,Nat.pow_zero,Nat.one_mul]
      exact spot_eq hw
    · rw [← hz]
      exact address hw hr hk
  have hb := budget hs
  have hc : slots A (code l t) 0 Z (j*3^l) = (A.card : ℝ) := by
    simp [slots,cohort,pin,Nat.mod_one]
  rw [hc] at hb
  calc
    _ = (∑ a ∈ S, amount A (code l t) 0 t a) / A.card := by
      rw [div_eq_mul_inv,sum_mul]
      refine sum_congr rfl ?_
      intro a ha
      have hr : rank a.2 + 5 ≤ l := by rw [(h a ha).2.2.1]; exact hk
      rw [decode_eq A hr,amount]
      ring
    _ ≤ 1 := div_le_one_of_le₀ hb (Nat.cast_nonneg _)

theorem decoder (l t : ℕ) (A : Finset ℕ) (unit : ∀ x ∈ A, x%3 ≠ 0)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) :
    Decoder l t A (decode l t A) := by
  constructor
  · intro a ha hw
    by_cases hk : rank a.2 + 5 ≤ l
    · have hA : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,ha⟩)
      rw [decode_eq A hk]
      exact div_pos (mul_pos (div_pos (by positivity) hA)
        (maskFlow.product_pos (unit _ ha) hw.1)) (den_pos _ _ _ _ (unit _ ha) hw.1)
    · rw [decode_high A hk]; positivity
  · intro S k j Z h
    by_cases hk : k+5 ≤ l
    · exact low unit hk h
    · exact high inj hk h

#print axioms decoder
end CollatzLocal.TritCube.Path.Fan.Tide.Read
end
end
