module
public import FanDecodeRead
import Mathlib.Tactic.Ring

/-!
# A decoder for singleton and paired binary digits

A fixed number of turns and a fixed terminal address determine the exact
integer code at the empty word. This permits arbitrary injective codes of
the specified form, even if the number of code values exceeds 2^t.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset Predict

set_option maxHeartbeats 550000

theorem decoder_of_injective (l t : ℕ) (A : Finset ℕ) (Q : Bool → ℝ) (ds : List ℕ)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (hQ : ∀ e, 0 < Q e) (hd : ∀ d ∈ ds, d ≤ 2) (hlen : ds.sum = t) :
    Decoder l t A (decode l t A Q ds) := by
  constructor
  · intro a ha h
    exact decode_pos hQ ha (h.2.trans hlen.symm)
  intro S k j Z h
  have hrs : ∀ a ∈ S, Prefix.Node A (code l t) 0 ds.sum k Z (j*3^l) a := by
    intro a ha
    obtain ⟨hx,hs,hk,hj,hz⟩ := h a ha
    refine ⟨hx,hs.2.trans hlen.symm,hk,?_⟩
    rw [← hj,← hz,Nat.pow_zero,Nat.one_mul]
    exact spot_eq hs
  have hb := Prefix.budget inj hQ hd hrs
  have hc : Prefix.slots A (code l t) 0 Z (j*3^l) = (A.card : ℝ) := by
    simp [Prefix.slots,cohort,Prefix.pin,Nat.mod_one]
  rw [hc] at hb
  calc
    _ = (∑ a ∈ S, Prefix.value A (code l t) Q 0 ds a) / A.card := by
      rw [div_eq_mul_inv,sum_mul]
      refine sum_congr rfl ?_
      intro a _
      rw [decode,Prefix.value,hlen]
      ring
    _ ≤ 1 := div_le_one_of_le₀ hb (Nat.cast_nonneg _)

/-- The binary code setting for the density comparison. -/
theorem decoder (l t : ℕ) (A : Finset ℕ) (Q : Bool → ℝ) (ds : List ℕ)
    (ht : 3^l ≤ 2^t) (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (hQ : ∀ e, 0 < Q e) (hd : ∀ d ∈ ds, d ≤ 2) (hlen : ds.sum = t) :
    Decoder l t A (decode l t A Q ds) := by
  have _ := ht
  exact decoder_of_injective l t A Q ds inj hQ hd hlen

#print axioms decoder_of_injective
#print axioms decoder
end CollatzLocal.TritCube.Path.Fan
end
end
