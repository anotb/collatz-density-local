module

public import Level.Five.ClockTrace
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Each inverse odd step saves a factor of three in the upper height. -/

@[expose] public section
namespace CollatzLocal.Gate
open CollatzLocal.Five FourRoute

theorem trace_three {u t r E : ℕ} (h : Trace u t r E) : 3 ^ r * t ≤ 2 ^ E * u := by
  induction h with
  | refl => simp
  | @doubles v r E p d ih =>
    rw [Nat.add_comm E d, pow_add, Nat.mul_assoc, Nat.mul_left_comm (3 ^ r)]
    exact Nat.mul_le_mul_left _ ih
  | @letter v r E d t p hd ht he ih =>
    calc
      _ = 3 ^ r * (3 * t) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 3 ^ r * (3 * t + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = 2 ^ d * (3 ^ r * v) := by rw [he, Nat.mul_left_comm]
      _ ≤ 2 ^ d * (2 ^ E * u) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.add_comm E d, pow_add, Nat.mul_assoc]

end CollatzLocal.Gate
end
