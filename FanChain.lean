module
public import FanChainEntropy
public import FanChainBands
public import FanForecastWin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The forecast price for a finite set of injective binary codes

The source-dependent part of the price uses exactly the entropy deficit
t−lg |A|. The hypotheses Rates contain only the separate date estimates.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Predict
set_option maxHeartbeats 1200000

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {i p l t : ℕ} {q : Kernel}

variable {δ : ℕ → ℝ}

theorem reader_bound (h : Rates q A (code l t) Q t δ) (hA : A.Nonempty) (ht : 92 < t)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (hr : ∀ x ∈ A, code l t x < 2^t) :
    joint q A t (reader l t A Q 92) ≤ 0.42 * ((t:ℝ)-lg A.card) + 0.8 +
      (1.73*4.85 + 0.012*92 + 0.0304 + 0.00014*t) / Real.log 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb := reader_nats h hA ht
  rw [bits_sum hA inj hr] at hb
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hb]

theorem reader_code (h : Rates q A (code l t) Q t δ) (hA : A.Nonempty) (ht : 92 < t)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) (hl : 3^l ≤ 2^t) :
    joint q A t (reader l t A Q 92) ≤ 0.42 * ((t:ℝ)-lg A.card) + 0.8 +
      (1.73*4.85 + 0.012*92 + 0.0304 + 0.00014*t) / Real.log 2 :=
  reader_bound h hA ht inj fun x _ => (Nat.mod_lt (2^t*x) (by exact Nat.pow_pos (by decide) : 0 < 3^l)).trans_le hl

theorem win_bound {m k F d : ℕ} {W G : ℕ → ℝ} {mask : Kernel} {ε H : ℝ} {B : Finset ℕ}
    (sheet : Sheet m l t k F q mask W G Q ε H) (h : Rates q A (code l t) Q t δ)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%3 ≠ 0) (ht : 92 < t)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) (hl : 3^l ≤ 2^t)
    (hB : 3/2 * (B.card:ℝ) / 3^m * 2^d ≤ 1)
    (slack : H + (0.42 * ((t:ℝ)-lg A.card) + 0.8 +
        (1.73*4.85 + 0.012*92 + 0.0304 + 0.00014*t) / Real.log 2) <
        d - ((d:ℝ)+7)*ε - 3/(256*Real.log 2)) :
    ∃ x ∈ A, 1/2^F < gain x t m k B :=
  win sheet hA hx inj ht (reader_code h hA ht inj hl) hB slack

#print axioms reader_bound
#print axioms win_bound
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
