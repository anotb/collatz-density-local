module
public import FanForecastRead
import Mathlib.Tactic.Ring

/-! The sequential single-letter forecast gives an admissible decoder. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Prefix
set_option maxHeartbeats 1500000

theorem decoder (l t : ℕ) (A : Finset ℕ) (Q : Bool → ℝ) (s : ℕ)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (hQ : ∀ e, 0 < Q e) : Decoder l t A (decode l t A Q s) := by
  constructor
  · intro a ha h
    exact decode_pos hQ ha h.2
  intro S k j Z h
  have hrs : ∀ a ∈ S, Node A (code l t) 0 t k Z (j*3^l) a := by
    intro a ha
    obtain ⟨hx,hs,hk,hj,hz⟩ := h a ha
    refine ⟨hx,hs.2,hk,?_⟩
    rw [← hj,← hz,Nat.pow_zero,Nat.one_mul]
    exact spot_eq hs
  have hb := budget (s:=s) inj hQ hrs
  have hc : slots A (code l t) 0 Z (j*3^l) = (A.card : ℝ) := by
    simp [slots,Predict.cohort,pin,Nat.mod_one]
  rw [hc] at hb
  calc
    _ = (∑ a ∈ S, value A (code l t) Q s 0 t a) / A.card := by
      rw [div_eq_mul_inv,sum_mul]
      refine sum_congr rfl ?_
      intro a _
      rw [decode,value]
      ring
    _ ≤ 1 := div_le_one_of_le₀ hb (Nat.cast_nonneg _)

#print axioms decoder
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
