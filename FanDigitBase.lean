module
public import FanSigns
public import FanChainDefs
public import FanForecastDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Conditional biases and binary digits, allowing either child to have mass zero. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Look
open Finset Forecast
set_option maxHeartbeats 1200000

theorem bit_digit (v i : ℕ) : bit (digit v i) = v / 2^i % 2 := by
  unfold bit digit
  rcases Nat.mod_two_eq_zero_or_one (v / 2^i) with h|h <;> simp [h]

theorem bit_pair (v i : ℕ) :
    v / 2^i % 4 = bit (digit v i) + 2 * bit (digit v (i+1)) := by
  rw [bit_digit, bit_digit, pow_succ, ← Nat.div_div_eq_div_mul]
  change v / 2^i % (2*2) = _
  exact Nat.mod_mul

theorem sg_not_digit (d : Bool) : sg (!d) = -sg d := by
  cases d <;> simp [sg]

theorem sg_xor_digit (d u : Bool) : sg (d ^^ u) = sg d * sg u := by
  cases d <;> cases u <;> norm_num [sg]

theorem sg_parity (k : ℕ) : sg (decide (k%2=1)) = (-1:ℝ)^k := by
  have h : (-1:ℝ)^k = (-1:ℝ)^(k%2) := by
    calc
      _ = (-1:ℝ)^(k%2 + 2*(k/2)) := congrArg ((-1:ℝ)^·) (Nat.mod_add_div k 2).symm
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one k with he|he <;> norm_num [he,sg]

variable {A : Finset ℕ} {r : ℕ → ℕ} {i p x : ℕ}

/-- No division by a child weight. -/
theorem weight_bias (A : Finset ℕ) (r : ℕ → ℕ) (hp : p < 2^i) (d : Bool) :
    weight A r (i+1) (p+2^i*bit d) =
      weight A r i p * probBit (bias A r i p) d := by
  have hc := weight_children A r hp
  have h0 := weight_nn A r (i+1) p
  have h1 := weight_nn A r (i+1) (p+2^i)
  rw [probBit,bias_eq,← sub_div]
  rcases (weight_nn A r i p).eq_or_lt with hz|h
  · rw [← hz,zero_mul]
    cases d <;> simp [bit] <;> linarith
  have hx : weight A r i p *
      ((weight A r (i+1) p - weight A r (i+1) (p+2^i)) / weight A r i p) =
      weight A r (i+1) p - weight A r (i+1) (p+2^i) :=
    mul_div_cancel₀ _ h.ne'
  cases d <;> simp [bit,sg] <;> linarith only [hc,hx]

theorem theta_bias (hp : p < 2^i) (h : 0 < weight A r i p) (d : Bool) :
    theta A r i 1 p (bit d) = probBit (bias A r i p) d := by
  change weight A r (i+1) (p+2^i*bit d) / weight A r i p = _
  rw [weight_bias A r hp, mul_div_cancel_left₀ _ h.ne']

theorem theta_pair_bias (hp : p < 2^i) (h : 0 < weight A r i p) (d a : Bool) :
    theta A r i 2 p (bit d + 2*bit a) =
      probBit (bias A r i p) d * probBit (bias A r (i+1) (p+2^i*bit d)) a := by
  have hc : p+2^i*bit d < 2^(i+1) := by
    rw [Nat.pow_succ]
    cases d <;> simp [bit] <;> omega
  change weight A r (i+1+1) (p+2^i*(bit d + 2*bit a)) / weight A r i p = _
  rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,← Nat.pow_succ,
      weight_bias A r hc, weight_bias A r hp, mul_assoc, mul_div_cancel_left₀ _ h.ne']

#print axioms theta_bias
#print axioms theta_pair_bias
#print axioms sg_parity
end CollatzLocal.TritCube.Path.Fan.Look
end
end
