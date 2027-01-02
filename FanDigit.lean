module
public import FanDigitShift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact normalizers for a singleton and its one-bit forecast. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Look
open Finset
set_option maxHeartbeats 1800000

private theorem mix_bit (z : ℝ) (c : Bool) :
    2 * (q false * probBit z (c ^^ false) + q true * probBit z (c ^^ true)) =
      1 + b * sg c * z := by
  cases c <;> norm_num [q,probBit,b,sg] <;> ring

private theorem one_sum (f : List Bool → ℝ) :
    ∑ w ∈ words 1, f w = f [false] + f [true] := by
  rw [show words 1 = {[false], [true]} by decide +kernel]
  simp

private theorem pair_sum (f : List Bool → ℝ) (u : Bool) :
    ∑ w ∈ words 2, f w =
      (f [false,u] + f [true,u]) + (f [false,!u] + f [true,!u]) := by
  rw [show words 2 = {[false,false],[true,false],[false,true],[true,true]} by decide +kernel]
  cases u <;> simp <;> ac_rfl

private theorem mix_pair (z y : ℝ) (d c w : Bool) :
    4 * (qprod q [false,w] * (probBit z d * probBit y (c ^^ false)) +
         qprod q [true,w] * (probBit z d * probBit y (c ^^ true))) =
    (1+sg d*z) * q w * (1+b*sg c*y) := by
  rw [← mix_bit]
  simp [qprod,probBit]
  ring

private theorem normalize_pair (z : ℝ) (y : Bool → ℝ) (d a v u : Bool) (R : ℝ)
    (h : 0 < 1+sg d*sg u*b*z) :
    (1+sg d*z) * q u * (1+b*(sg a*sg v)*y d) +
    (1+sg (!d)*z) * q (!u) * (1+b*(-(sg a*sg d*R))*y (!d)) =
     (1+sg d*sg u*b*z) * (1+b*high z y d a v u R) := by
  have h1 : (1+sg d*sg u*b*z) * post z d u = (1+sg d*z) * q u :=
    mul_div_cancel₀ _ h.ne'
  have h2 : (1+sg d*sg u*b*z) * (1 - post z d u) = (1+sg (!d)*z) * q (!u) := by
    rw [mul_sub,mul_one,h1,sg_not_digit]
    cases u <;> cases d <;> norm_num [q,sg,b] <;> ring
  rw [← h1,← h2,high]
  ring

variable {A : Finset ℕ} {x : ℕ}

theorem D_one (r : ℕ → ℕ) (hx : x ∈ A) (i K : ℕ) (u : Bool) :
    D A r q x i 1 K [u] =
      1 + sg (digit (r x) i) * sg u * b * Forecast.bias A r i (r x % 2^i) := by
  have hp := Nat.mod_lt (r x) (Nat.two_pow_pos i)
  have hc : 0 < Forecast.weight A r i (r x % 2^i) := cohort_pos r hx i
  rw [D,one_sum,Nat.pow_one,← bit_digit]
  simp only [singleton_shift,theta_bias hp hc,qprod,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,pow_one]
  rw [mix_bit,sg_xor_digit]
  ring

theorem D_two (r : ℕ → ℕ) (hx : x ∈ A) (i k : ℕ) (v u : Bool) :
    D A r q x i 2 (k + bit v + bit u) [v,u] =
    D A r q x i 1 (k + bit v + bit u) [u] *
      (1 + b * high (Forecast.bias A r i (r x % 2^i))
        (fun d => Forecast.bias A r (i+1) (r x % 2^i + 2^i * bit d))
        (digit (r x) i) (digit (r x) (i+1)) v u ((-1:ℝ)^k)) := by
  have hp := Nat.mod_lt (r x) (Nat.two_pow_pos i)
  have hc : 0 < Forecast.weight A r i (r x % 2^i) := cohort_pos r hx i
  have h : 0 < D A r q x i 1 (k + bit v + bit u) [u] :=
    D_pos q_pos hx rfl
  rw [D_one r hx] at h ⊢
  rw [D,pair_sum _ u,show (2:ℝ)^2=4 by norm_num,show (2:ℕ)^2=4 by decide,bit_pair]
  simp only [same_shift,other_shift,theta_pair_bias hp hc]
  rw [mul_add,mix_pair,mix_pair,sg_xor_digit,sg_not_digit (_ ^^ _),sg_xor_digit,sg_xor_digit,sg_parity]
  exact normalize_pair _ (fun e => Forecast.bias A r (i+1) (r x % 2^i + 2^i * bit e))
    _ _ v u _ h

theorem D_two_div (r : ℕ → ℕ) (hx : x ∈ A) (i k : ℕ) (v u : Bool) :
    D A r q x i 2 (k + bit v + bit u) [v,u] /
    D A r q x i 1 (k + bit v + bit u) [u] =
      (1 + b * high (Forecast.bias A r i (r x % 2^i))
        (fun d => Forecast.bias A r (i+1) (r x % 2^i + 2^i * bit d))
        (digit (r x) i) (digit (r x) (i+1)) v u ((-1:ℝ)^k)) := by
  have hc : 0 < D A r q x i 1 (k + bit v + bit u) [u] := D_pos q_pos hx rfl
  rw [D_two r hx,mul_div_cancel_left₀ _ hc.ne']

#print axioms D_one
#print axioms D_two
#print axioms D_two_div
end CollatzLocal.TritCube.Path.Fan.Look
end
end
