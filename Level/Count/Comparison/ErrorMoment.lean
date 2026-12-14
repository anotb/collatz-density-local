module

public import Level.FixedTime.Count
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An exponential price for a whole endpoint tail

For a deviation v in n fair bits, apply x ≤ exp(x - 1) to the
positive part of the count error. With the same tilt as the binomial
tail estimate this yields n/(v e) times exp(-v²/(2n)).
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens.Level.FixedTime

namespace Endpoint

def power (n v : ℕ) : ℕ := 5 * v ^ 2 / n
def num (n v : ℕ) : ℕ := 10 * n * 200 ^ power n v
def den (n v : ℕ) : ℕ := 27 * v * 221 ^ power n v
noncomputable def cap (n v : ℕ) : ℝ := num n v / (den n v : ℝ)

variable {n v h : ℕ}

theorem den_pos (n : ℕ) (hv : 0 < v) : 0 < den n v := by unfold den; positivity

private theorem price (hn : 0 < n) (hv : 0 < v) :
    (n : ℝ) / (v * Real.exp 1) * Real.exp (-((v : ℝ) ^ 2 / (2 * n))) ≤ cap n v := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have ht : 221 / 200 ≤ Real.exp (1 / 10) := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
    rw [← Real.exp_nat_mul]
    norm_num
    linarith only [Real.exp_one_gt_d9]
  have hh : (power n v : ℝ) * n ≤ 5 * (v : ℝ) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self (5 * v ^ 2) n
  have he : (221 / 200 : ℝ) ^ power n v ≤ Real.exp ((v : ℝ) ^ 2 / (2 * n)) := by
    refine (pow_le_pow_left₀ (by positivity) ht (power n v)).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, le_div_iff₀ (by positivity)]
    linarith only [hh]
  have hb : 27 / 10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
  calc
    _ ≤ (n : ℝ) / (v * (27 / 10) * (221 / 200) ^ power n v) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb hv'.le) he (by positivity) (by positivity)
    _ = cap n v := by
      unfold cap num den
      push_cast
      rw [div_pow]
      field_simp

private theorem mgf (n : ℕ) (l : ℝ) :
    (∑ w ∈ allWords n, Real.exp (l * ((ones w : ℝ) - n / 2))) ≤
      2 ^ n * Real.exp (n * l ^ 2 / 8) := by
  rw [sum_exp_ones]
  have hc : Real.exp (l / 2) + Real.exp (-(l / 2)) ≤ 2 * Real.exp (l ^ 2 / 8) := by
    have h := Real.cosh_le_exp_half_sq (l / 2)
    rw [Real.cosh_eq, show (l / 2) ^ 2 / 2 = l ^ 2 / 8 by ring] at h
    linarith only [h]
  refine (pow_le_pow_left₀ (by positivity) hc n).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

private theorem excess_cap (hn : 0 < n) (hv : 0 < v) (f : ℕ → ℝ) (l : ℝ)
    (hl : l ^ 2 = (2 * (v : ℝ) / n) ^ 2)
    (hg : ∀ i, f i = 0 ∨ (v : ℝ) / n * f i =
      l * ((i : ℝ) - n / 2) - (v : ℝ) ^ 2 / n) :
    (∑ w ∈ allWords n, ((2 : ℝ) ^ w.length)⁻¹ * f (ones w)) ≤ cap n v := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  let K := (n : ℝ) / (v * Real.exp 1)
  have hK : 0 < K := by unfold K; positivity
  have ht (i : ℕ) : f i ≤ K * Real.exp (-((v : ℝ) ^ 2 / n)) *
      Real.exp (l * ((i : ℝ) - n / 2)) := by
    rcases hg i with hi | hi
    · rw [hi]
      positivity
    rw [mul_assoc, ← Real.exp_add, neg_add_eq_sub, ← hi, show
      K * Real.exp ((v : ℝ) / n * f i) =
        (n : ℝ) / v * Real.exp ((v : ℝ) / n * f i - 1) by
          unfold K
          rw [Real.exp_sub]
          field_simp]
    have h := Real.add_one_le_exp ((v : ℝ) / n * f i - 1)
    rw [sub_add_cancel] at h
    exact (le_of_eq (by field_simp)).trans
      (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (n : ℝ) / v))
  refine le_trans ?_ (price hn hv)
  calc
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * (K * Real.exp (-((v : ℝ) ^ 2 / n)) *
        (∑ w ∈ allWords n, Real.exp (l * ((ones w : ℝ) - n / 2)))) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun w hw => ?_
      rw [mem_allWords.mp hw]
      exact mul_le_mul_of_nonneg_left (ht _) (by positivity)
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * (K * Real.exp (-((v : ℝ) ^ 2 / n)) *
        (2 ^ n * Real.exp (n * l ^ 2 / 8))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mgf _ _) (by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_left_comm (K * Real.exp _) ((2 : ℝ) ^ n), inv_mul_cancel_left₀ (by positivity),
        mul_assoc, ← Real.exp_add, hl]
      have he : -((v : ℝ) ^ 2 / n) + n * (2 * (v : ℝ) / n) ^ 2 / 8 =
          -((v : ℝ) ^ 2 / (2 * n)) := by field_simp; ring
      rw [he]

theorem shortfall_cap (hn : 0 < n) (hv : 0 < v) (he : n = 2 * h + v) :
    (∑ w ∈ allWords n, ((2 : ℝ) ^ w.length)⁻¹ * 2 * ((h - ones w : ℕ) : ℝ)) ≤
      cap n v := by
  simp only [mul_assoc]
  refine excess_cap hn hv (fun i => 2 * ((h-i : ℕ) : ℝ)) (-(2 * (v : ℝ) / n))
    (neg_sq _) ?_
  intro i
  by_cases hi : h ≤ i
  · left; simp [Nat.sub_eq_zero_of_le hi]
  right
  have hr : (n : ℝ) = 2 * h + v := by exact_mod_cast he
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.cast_sub (le_of_not_ge hi)]
  field_simp
  rw [hr]
  ring

theorem surplus_cap (hn : 0 < n) (hv : 0 < v) (he : n + v = 2 * h) :
    (∑ w ∈ allWords n, ((2 : ℝ) ^ w.length)⁻¹ * 2 * ((ones w - h : ℕ) : ℝ)) ≤
      cap n v := by
  simp only [mul_assoc]
  refine excess_cap hn hv (fun i => 2 * ((i-h : ℕ) : ℝ)) (2 * (v : ℝ) / n) rfl ?_
  intro i
  by_cases hi : i ≤ h
  · left; simp [Nat.sub_eq_zero_of_le hi]
  right
  have hr : (n : ℝ) = 2 * h - v := eq_sub_of_add_eq (by exact_mod_cast he)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.cast_sub (le_of_not_ge hi)]
  field_simp
  rw [hr]
  ring

end Endpoint
end CollatzLocal.Narrow
end
