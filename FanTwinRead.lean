module
public import FanTwinReadTree
public import FanTwinBounds
public import FanTideRead
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The paired forecast defines a normalized decoder on each exact row. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Prefix Look Forecast Read
open scoped Classical
set_option maxHeartbeats 1850000

variable {l t k j Z : ℕ} {A : Finset ℕ} {S : Finset Item}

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
  have hb := Twin.budget hs
  have hc : slots A (code l t) 0 Z (j*3^l) = (A.card : ℝ) := by
    simp [slots,Predict.cohort,pin,Nat.mod_one]
  rw [hc] at hb
  calc
    _ = (∑ a ∈ S, pay A (code l t) 0 t a) / A.card := by
      rw [div_eq_mul_inv,sum_mul]
      refine sum_congr rfl ?_
      intro a ha
      have hr : rank a.2 + 5 ≤ l := by rw [(h a ha).2.2.1]; exact hk
      rw [decode,ite_eq_left hr,Read.decode_eq A hr,pay,amount]
      ring
    _ ≤ 1 := div_le_one_of_le₀ hb (Nat.cast_nonneg _)

theorem decoder (l t : ℕ) (A : Finset ℕ) (unit : ∀ x ∈ A, x%3 ≠ 0)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) :
    Decoder l t A (decode l t A) := by
  have old := Read.decoder l t A unit inj
  constructor
  · intro a ha hw
    rw [decode]
    refine mul_pos (old.pos a ha hw) ?_
    split
    · exact boost_pos _ _ _ _ _ _ (unit _ ha) hw.1
    · exact zero_lt_one
  · intro S k j Z h
    by_cases hk : k+5 ≤ l
    · exact low unit hk h
    · refine le_trans (le_of_eq (sum_congr rfl ?_)) (old.row S k j Z h)
      intro a ha
      rw [decode,(h a ha).2.2.1,ite_eq_right hk,mul_one]

#print axioms decoder

end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
