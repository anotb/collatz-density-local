module

public import Level.Five.PrefixCrestFinal

/-!
# The last 84 trits of a large binary cut

There is room to discard the whole event of fewer than 85 trits left,
including exhausted counts. Tilt by 4/3. Three powers of the growth
rate of the comparison, together with five tilted fair bits, fit below
three powers of 4/3. This reduces the full range to one integer check.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five Five.Marked
noncomputable section

variable {s n : ℕ} {A : ℝ}

private theorem power_growth (hs : 1158 ≤ s) (ha : A ≤ 200 * Weight.P s) :
    A ≤ 31600000 * Swap.t ^ (s-1158) := by
  have h := Weight.P_growth hs
  rw [Weight.P_1158] at h
  refine ha.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 200)).trans ?_)
  have ht := Weight.t_pos
  linarith only [mul_le_mul_of_nonneg_left Weight.top_le (pow_pos ht (s-1158)).le]

theorem power_small (hs : 1158 ≤ s) (ha : A ≤ 200 * Weight.P s) :
    A ≤ 1/100 * Swap.t ^ (s-85) := by
  have hh : 31600000 ≤ (1 : ℝ)/100 * Swap.t ^ 1073 := by
    rw [Swap.t, div_pow, one_div, inv_mul_eq_div,
      le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    exact_mod_cast (show 31600000 * 100 * (40 : ℕ)^1073 ≤ 41^1073 by decide +kernel)
  rw [show s-85 = 1073 + (s-1158) by omega, pow_add, ← mul_assoc]
  exact (power_growth hs ha).trans
    (mul_le_mul_of_nonneg_right hh (pow_pos Weight.t_pos _).le)

private theorem power_endpoint :
    31600000 * (7/6 : ℝ)^1851 ≤ 1/200 * (4/3 : ℝ)^1074 := by
  rw [div_pow, div_pow, one_div, inv_mul_eq_div, ← mul_div_assoc, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show 31600000 * (7 : ℕ)^1851 * (3^1074 * 200) ≤ 4^1074 * 6^1851
    by decide +kernel)

private theorem power_increment (d m : ℕ) (h : 3*m ≤ 5*d) :
    Swap.t ^ d * (7/6 : ℝ)^m ≤ (4/3 : ℝ)^d := by
  have ht := Weight.t_pos
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, pow_right_comm Swap.t, ← pow_mul (7/6 : ℝ), pow_right_comm (4/3 : ℝ)]
  have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7/6)
    (show m*3 ≤ 5*d by omega)
  rw [pow_mul _ 5 d] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (Swap.t ^ 3) ^ d)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num [Swap.t]) _

private theorem power_slope (hs : 1158 ≤ s) (hn : 200 * n ≤ 317 * s + 3000)
    (ha : A ≤ 200 * Weight.P s) :
    A * (7/6 : ℝ)^n ≤ 1/200 * (4/3 : ℝ)^(s-84) := by
  have ht := Weight.t_pos
  have hi := power_increment (s-1158) (n-1851) (by omega)
  have h := mul_le_mul power_endpoint hi (by positivity) (by positivity)
  rw [show s-84 = 1074 + (s-1158) by omega, pow_add, ← mul_assoc]
  refine le_trans ?_ h
  rw [mul_mul_mul_comm, ← pow_add]
  exact mul_le_mul (power_growth hs ha)
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)

theorem power_tail (hs : 1158 ≤ s) (hn : 200 * n ≤ 317 * s + 3000)
    (ha : A ≤ 200 * Weight.P s) (hp : 0 ≤ A) :
    A * avg n (fun j => if s-j < 85 then 1 else 0) ≤ 1/200 := by
  have h : avg n (fun j => (4/3 : ℝ)^j) = (7/6 : ℝ)^n := by
    rw [avg_words, Kraw.weight_sum, ← div_pow]
    norm_num
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (4/3 : ℝ)^(s-84))
  refine le_trans ?_ (power_slope hs hn ha)
  rw [mul_assoc, ← h]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [mul_comm, ← avg_mul]
  refine avg_mono fun j _ => ?_
  split
  · rw [mul_one]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [mul_zero]
    positivity

end
end CollatzLocal.Narrow
end
