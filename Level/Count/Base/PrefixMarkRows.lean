module

public import Level.Count.Base.PrefixMarkFinite
import Mathlib.Algebra.BigOperators.Field

/-!
# Exact transfer rows for the finite marked test

An appended bit contributes one half of its parent's mass. A new one
also rotates that parent by the character at its current count. The
last row needed at total `N` is the row after `N - 1` bits.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Binary

private theorem sum_snoc (k : ℕ) (g : BWord → ℂ) :
    ∑ w ∈ allWords (k + 1), g w =
      (∑ w ∈ allWords k, g (w ++ [false])) + ∑ w ∈ allWords k, g (w ++ [true]) := by
  rw [Kraw.sum_words_append, show allWords 1 = {[false], [true]} by decide, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by rw [sum_insert (by decide), sum_singleton]

private theorem snoc_scale (s k : ℕ) (x : ResidueGroup s) (w : BWord) :
    x * ((num w : ResidueGroup s) * 2) * 2⁻¹ ^ (k + 1) = x * num w * 2⁻¹ ^ k := by
  rw [pow_succ]
  linear_combination (x * num w * 2⁻¹ ^ k) * (ZMod.mul_inv_of_unit _ (isUnit_two_residueGroup s))

private theorem snoc_false (s k : ℕ) (x : ResidueGroup s) (w : BWord) :
    fxChar s (-(x * (num (w ++ [false]) : ResidueGroup s) * 2⁻¹ ^ (k + 1))) =
      fxChar s (-(x * (num w : ResidueGroup s) * 2⁻¹ ^ k)) := by
  rw [Kraw.num_append, show num [false] = 0 by decide, mul_zero, add_zero,
    List.length_singleton, pow_one, Nat.cast_mul, Nat.cast_ofNat, snoc_scale]

private theorem snoc_true (s k : ℕ) (x : ResidueGroup s) (w : BWord) :
    fxChar s (-(x * (num (w ++ [true]) : ResidueGroup s) * 2⁻¹ ^ (k + 1))) =
      fxChar s (-(3 ^ ones w * (x * 2⁻¹ ^ (k + 1)))) *
        fxChar s (-(x * (num w : ResidueGroup s) * 2⁻¹ ^ k)) := by
  rw [Kraw.num_append, show num [true] = 1 by decide, mul_one, List.length_singleton,
    pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    mul_add, add_mul, snoc_scale, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem packet_update (s k j : ℕ) (x : ResidueGroup s) :
    packet s (k + 1) j x = packet s k j x +
      if j = 0 then 0 else fxChar s (-(3 ^ (j - 1) * (x * 2⁻¹ ^ (k + 1)))) *
        packet s k (j - 1) x := by
  rw [packet, part, sum_filter, sum_snoc]
  congr 1
  · rw [packet, part, sum_filter]
    simp only [ones_append, show ones [false] = 0 by decide, Nat.add_zero, snoc_false]
  · simp only [ones_append, show ones [true] = 1 by decide]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.add_one, Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      rw [← sum_filter, packet, part, mul_sum]
      exact sum_congr rfl fun w hw => by rw [snoc_true, (mem_filter.mp hw).2]

/-- Count-`j` entry after `k` fair bits at ambient depth `s`. -/
noncomputable def entry (s k j : ℕ) (x : ResidueGroup s) : ℂ :=
  packet s k j x / 2 ^ k

theorem entry_initial (s j : ℕ) (x : ResidueGroup s) :
    entry s 0 j x = if j = 0 then 1 else 0 := by
  rw [entry, packet, part, sum_filter, allWords, sum_singleton]
  cases j <;> simp [num]

theorem entry_zero (s k : ℕ) (x : ResidueGroup s) :
    entry s (k + 1) 0 x = entry s k 0 x / 2 := by
  rw [entry, entry, packet_update, ite_eq_left rfl, add_zero, pow_succ, div_div]

theorem entry_succ (s k j : ℕ) (x : ResidueGroup s) :
    entry s (k + 1) (j + 1) x =
      (entry s k (j + 1) x + fxChar s (-(3 ^ j * (x * 2⁻¹ ^ (k + 1)))) * entry s k j x) / 2 := by
  rw [entry, entry, entry, packet_update, ite_eq_right (by omega : ¬ j + 1 = 0),
    Nat.add_sub_cancel, pow_succ (2 : ℂ), ← mul_div_assoc, ← add_div, div_div]

theorem packetSum_eq (d N : ℕ) (x : ResidueGroup (d + 1)) :
    packetSum d N x = (∑ k ∈ range N, ‖entry (d + 1) k d x‖) / 2 := by
  rw [packetSum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [entry, norm_div, norm_pow, Complex.norm_ofNat, div_div, pow_succ]

end CollatzLocal.Five.Marked
end
