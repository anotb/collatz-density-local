module
public import FanDigit
public import FanChain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Average a local observation under the exact conditional frequencies of the given codes. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

namespace Look
open Forecast Predict

theorem digit_step (v i : ℕ) :
    v % 2^(i+1) = v % 2^i + 2^i * bit (digit v i) := by
  rw [bit_digit,Nat.pow_succ,Nat.mod_mul]

theorem weight_step (A : Finset ℕ) (r : ℕ → ℕ) {i p : ℕ} (hp : p < 2^i) (d : Bool) :
    ((cohort A r i p).filter (fun x => digit (r x) i = d)).card =
      Forecast.weight A r i p * probBit (bias A r i p) d := by
  rw [← weight_bias A r hp d,Forecast.weight]
  congr 2
  ext x
  simp only [cohort,mem_filter,and_assoc,digit_step]
  have hx := Nat.mod_lt (r x) (Nat.two_pow_pos i)
  cases d <;> cases digit (r x) i <;> simp only [bit,Bool.false_eq_true,ite_false,ite_true,
    Nat.mul_zero,Nat.mul_one] <;> simp <;> omega

theorem avg_digit (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) (f : ℕ → Bool → ℝ) :
    avg A (fun x => f (r x%2^i) (digit (r x) i)) =
    avg A (fun x => expBit (bias A r i (r x%2^i)) (f (r x%2^i))) := by
  have hm : ∀ x ∈ A, r x%2^i ∈ range (2^i) :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos i))
  unfold avg
  congr 1
  rw [← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm
    (fun x => expBit (bias A r i (r x%2^i)) (f (r x%2^i)))]
  refine sum_congr rfl fun p hp => ?_
  let S := cohort A r i p
  calc
    _ = ∑ x ∈ S, f p (digit (r x) i) := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ = (∑ x ∈ S.filter (fun x => digit (r x) i = false), f p false) +
        ∑ x ∈ S.filter (fun x => digit (r x) i = true), f p true := by
      rw [sum_filter,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      cases digit (r x) i <;> simp
    _ = ∑ _x ∈ S, expBit (bias A r i p) (f p) := by
      simp only [sum_const,nsmul_eq_mul,S,weight_step A r (mem_range.mp hp),expBit]
      change _ = Forecast.weight A r i p * _
      ring
    _ = _ := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]

theorem avg_two (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) (f : ℕ → Bool → Bool → ℝ) :
    avg A (fun x => f (r x%2^i) (digit (r x) i) (digit (r x) (i+1))) =
    avg A (fun x =>
      let p := r x % 2^i
      expBit (bias A r i p) (fun d => expBit (bias A r (i+1) (p+2^i*bit d)) (f p d))) := by
  let g (p : ℕ) := f (p%2^i) (digit p i)
  have h (x : ℕ) : g (x % 2^(i+1)) = f (x%2^i) (digit x i) := by
    have hp := Nat.mod_lt x (Nat.two_pow_pos i)
    have he : digit (x % 2^(i+1)) i = digit x i := by
      rw [digit_step]
      have hx : (x % 2^i + 2^i * bit (digit x i)) / 2^i = bit (digit x i) := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hp,Nat.zero_add]
      rw [digit,hx]
      cases digit x i <;> rfl
    dsimp [g]
    rw [he,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ i))]
  have hh := avg_digit A r (i+1) g
  simp only [h] at hh
  rw [hh]
  conv_lhs =>
    enter [2,x,1]
    rw [digit_step]
  exact avg_digit A r i (fun p d => expBit (bias A r (i+1) (p+2^i*bit d)) (f p d))

end Look
#print axioms Look.avg_digit
#print axioms Look.avg_two
end CollatzLocal.TritCube.Path.Fan
end
end
