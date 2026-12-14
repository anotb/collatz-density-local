module

public import Level.Count.Base.GateBatchDigits
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Componentwise operations on packed natural numbers. -/

@[expose] public section
namespace CollatzLocal.Batch
open Finset

variable {n X i : ℕ} {f g : ℕ → ℕ}

theorem vec_mul (n c : ℕ) (f : ℕ → ℕ) : c * vec n f = vec n (fun i => c * f i) := by
  rw [vec, vec, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem vec_sum (n : ℕ) (f g : ℕ → ℕ) : vec n f + vec n g = vec n (fun i => f i + g i) := by
  simp only [vec, mul_add, sum_add_distrib]

theorem vec_diff (h : ∀ i < n, g i ≤ f i) :
    vec n f - vec n g = vec n (fun i => f i - g i) := by
  have hh : vec n (fun i => f i - g i) + vec n g = vec n f := by
    rw [vec_sum]
    exact vec_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem vec_zero (n : ℕ) : vec n (fun _ => 0) = 0 := by simp [vec]

theorem vec_inj (hf : Fits n f) (hg : Fits n g) (he : vec n f = vec n g) :
    ∀ i < n, f i = g i := by
  intro i hi
  rw [← digit_vec hf hi, ← digit_vec hg hi, he]

theorem vec_vanish (he : vec n f = 0) : ∀ i < n, f i = 0 := by
  intro i hi
  have h : base ^ i * f i ≤ vec n f :=
    single_le_sum (f := fun j => base ^ j * f j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  rw [he] at h
  exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero h)).resolve_left (Nat.pow_pos base_pos).ne'

theorem series (n : ℕ) : (base - 1) * vec n (fun _ => 1) + 1 = base ^ n := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    rw [vec_last, mul_one, mul_add, pow_succ']
    have hh : base - 1 + 1 = base := Nat.sub_add_cancel base_pos
    have hmul := congrArg (· * base ^ n) hh
    rw [add_mul, one_mul] at hmul
    omega

theorem ones (n : ℕ) : repeatOnes n = vec n (fun _ => 1) := by
  rw [repeatOnes, bound_pow, ← series n, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

theorem copies (c n : ℕ) : c * repeatOnes n = vec n (fun _ => c) := by
  rw [ones, vec_mul]
  simp only [mul_one]

theorem digit_mask (X Y i : ℕ) : digit (X &&& Y) i = digit X i &&& digit Y i := by
  rw [digit, digit, digit, base_two, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem vec_mask (hf : Fits n f) (hg : Fits n g) :
    vec n f &&& vec n g = vec n (fun i => f i &&& g i) := by
  refine digits_eq ((Nat.and_le_left ..).trans_lt (vec_lt hf)) ?_
  intro i hi
  rw [digit_mask, digit_vec hf hi, digit_vec hg hi]

theorem const_fits {c : ℕ} (h : c < base) : Fits n (fun _ => c) := fun _ _ => h

theorem top_bit {x : ℕ} (h : x < base) :
    x &&& high = if high ≤ x then high else 0 := by
  have ha : (x &&& high) / high = x / high &&& high / high := by
    rw [high_two, Nat.and_div_two_pow]
  have hb : (x &&& high) % high = x % high &&& high % high := by
    rw [high_two, Nat.and_mod_two_pow]
  have ht := Nat.mod_add_div (x &&& high) high
  rw [ha, hb, Nat.div_self (by decide : 0 < high), Nat.mod_self,
    Nat.and_zero, Nat.and_one_is_mod, zero_add] at ht
  rw [← ht]
  unfold high base at *
  split <;> omega

end CollatzLocal.Batch
end
