module
public import D37CarryPoly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A nonzero bit in a 32-bit lane of the square forces a pair. A smaller
sum contributes at most 1/2^32 of the threshold. All such terms together
are still too small to produce a false positive. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
open Batch Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem mod_bound (f : ℕ → ℕ) (n b m L : ℕ)
    (hf : ∀ i < n, b * (f i % m) ≤ L) :
    b * ((∑ i ∈ range n, f i)%m) ≤ n*L := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i hi => hf i (by omega))
    rw [sum_range_succ, Nat.add_mod, Nat.succ_mul]
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _))
    rw [mul_add]
    exact Nat.add_le_add ih (hf n (by omega))

theorem tiny_term {s j : ℕ} (h : s ≠ j) :
    (2:ℕ)^32 * (2^(32*s) % 2^(32*j+32)) ≤ 2^(32*j) := by
  rcases lt_or_gt_of_ne h with hl|hg
  · refine (Nat.mul_le_mul_left _ (Nat.mod_le _ _)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd : (2:ℕ)^(32*j+32) ∣ 2^(32*s) := pow_dvd_pow _ (by omega)
  rw [Nat.mod_eq_zero_of_dvd hd, mul_zero]
  exact Nat.zero_le _

theorem pair_of_bit {n A P j k : ℕ} (hn : n < 65536) (hs : Series n A P)
    (hk : k < 32) (hit : (P^2).testBit (32*j+k) = true) :
    ∃ a < n, ∃ b < n, digit A a + digit A b = j := by
  obtain ⟨f,hf,hp⟩ := hs
  by_contra! bad
  have hr (a b : ℕ) (ha : a < n) (hb : b < n) :
      (2:ℕ)^32 * (f a * f b % 2^(32*j+32)) ≤ 2^(32*j) := by
    rcases hf a ha with za|ea
    · simp [za]
    rcases hf b hb with zb|eb
    · simp [zb]
    rw [ea,eb,← pow_add,← mul_add]
    exact tiny_term (bad a ha b hb)
  have hsum : (2:ℕ)^32 * (P^2 % 2^(32*j+32)) ≤ n*(n*2^(32*j)) := by
    rw [pow_two,hp, sum_mul]
    apply mod_bound
    intro i hi
    rw [mul_sum]
    exact mod_bound _ _ _ _ _ (fun t ht => hr i t hi ht)
  have hs : n*n < 2^32 :=
    (Nat.mul_lt_mul_of_lt_of_lt hn hn).trans_le (by decide)
  have hu : P^2 % 2^(32*j+32) < 2^(32*j) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^32)
    rw [← mul_assoc] at hsum
    exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_right hs (by positivity))
  have ht := Nat.testBit_lt_two_pow
    (hu.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ k)))
  rw [Nat.testBit_mod_two_pow,hit, decide_eq_true (by omega)] at ht
  contradiction

#print axioms pair_of_bit
end CollatzLocal.CarryCheck
end
