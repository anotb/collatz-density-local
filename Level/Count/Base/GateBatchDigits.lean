module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Level.Count.Base.GateBatchBasic

/-! Radix arithmetic for parallel checks of finite parity words. -/

@[expose] public section
namespace CollatzLocal.Batch
open Finset

theorem base_pos : 0 < base := by decide
theorem base_two : base = 2 ^ 64 := by decide +kernel
theorem high_two : high = 2 ^ 63 := by decide +kernel
theorem twice : base = 2 * high := by decide

/-- Digits in increasing order of significance. -/
def vec (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, base ^ i * f i

def digit (X i : ℕ) := X / base ^ i % base

def Fits (n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < n, f i < base

variable {i n X : ℕ} {f g : ℕ → ℕ}

theorem bound_pow (n : ℕ) : bound n = base ^ n := by
  rw [bound, Nat.shiftLeft_eq, one_mul, pow_mul, base_two]

theorem vec_congr (h : ∀ i < n, f i = g i) : vec n f = vec n g :=
  sum_congr rfl fun i hi => congrArg (base ^ i * ·) (h i (mem_range.mp hi))

theorem vec_step (n : ℕ) (f : ℕ → ℕ) :
    vec (n + 1) f = f 0 + base * vec n (fun i => f (i + 1)) := by
  rw [vec, vec, sum_range_succ', mul_sum, pow_zero, one_mul, add_comm]
  refine congrArg (f 0 + ·) (sum_congr rfl fun i _ => ?_)
  rw [pow_succ', mul_assoc]

theorem vec_last (n : ℕ) (f : ℕ → ℕ) :
    vec (n + 1) f = vec n f + base ^ n * f n := sum_range_succ _ _

theorem fits_shift (h : Fits (n + 1) f) : Fits n (fun i => f (i + 1)) :=
  fun i hi => h (i + 1) (Nat.succ_lt_succ hi)

theorem vec_lt (h : Fits n f) : vec n f < base ^ n := by
  induction n generalizing f with
  | zero => simp [vec]
  | succ n ih =>
    have ht := Nat.mul_le_mul_left base (ih (fits_shift h))
    have hh := h 0 (Nat.zero_lt_succ n)
    rw [vec_step, pow_succ']
    change base * (_ + 1) ≤ _ at ht
    rw [Nat.mul_add, mul_one] at ht
    omega

theorem vec_digit (h : X < base ^ n) : vec n (digit X) = X := by
  induction n generalizing X with
  | zero =>
    rw [pow_zero] at h
    simp [vec, show X = 0 by omega]
  | succ n ih =>
    have hv : X / base < base ^ n := by
      rw [Nat.div_lt_iff_lt_mul base_pos, ← pow_succ]
      exact h
    have he : (fun i => digit X (i + 1)) = digit (X / base) := by
      funext i
      rw [digit, digit, Nat.div_div_eq_div_mul, pow_succ']
    rw [vec_step, he, ih hv, digit, pow_zero, Nat.div_one, Nat.mod_add_div]

theorem digit_vec (h : Fits n f) (hi : i < n) : digit (vec n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    rw [vec_step]
    cases i with
    | zero =>
      rw [digit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ base_pos,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fits_shift h) (Nat.lt_of_succ_lt_succ hi)

theorem digit_lt (X : ℕ) (n : ℕ) : Fits n (digit X) :=
  fun _ _ => Nat.mod_lt _ base_pos

theorem digits_eq (h : X < base ^ n) (he : ∀ i < n, digit X i = f i) :
    X = vec n f := (vec_digit h).symm.trans (vec_congr he)

end CollatzLocal.Batch
end
