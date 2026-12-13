module

public import Level.Family.Local
public import Mathlib.Analysis.Real.Sqrt

/-!
# Expansion in the odd inverse tree

We use the discrete inequality modulo 729 with a height-dependent
weight. Fourth powers suffice to justify every rounding of an edge.
-/

@[expose] public section
namespace FourRoute.Ten.Tree

open Finset

noncomputable def root (x : ℕ) : ℝ := Real.sqrt (Real.sqrt x)
noncomputable def wt (x : ℕ) : ℝ := val x / root x ^ 3

theorem root_nonneg (x : ℕ) : 0 ≤ root x := Real.sqrt_nonneg _

theorem root_pos {x : ℕ} (hx : 0 < x) : 0 < root x := by
  unfold root
  positivity

theorem root_pow (x : ℕ) : root x ^ 4 = x := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, root, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

theorem root_cube (x : ℕ) : (root x ^ 3) ^ 4 = (x : ℝ) ^ 3 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, root_pow]

theorem wt_nonneg (x : ℕ) : 0 ≤ wt x :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (root_nonneg x) _)

theorem edge_discount {u a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 16) (h : Legal u a) :
    (coeff a : ℝ) * root (child u a) ^ 3 ≤ 10000000 * root u ^ 3 := by
  have hn : (coeff a : ℝ) ^ 4 * 2 ^ (3 * a) ≤ 27 * 10 ^ 28 := by
    exact_mod_cast coeff_le ha hb
  have hy : 3 * (child u a : ℝ) ≤ 2 ^ a * (u : ℝ) := by
    exact_mod_cast (Nat.le_succ (3 * child u a)).trans (relation h).le
  have hu := root_nonneg u
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [mul_pow, mul_pow, root_cube, root_cube]
  have h1 := pow_le_pow_left₀ (by positivity) hy 3
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm a 3] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg (coeff a) (α := ℝ)) 4)
  have h3 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (u : ℝ) ^ 3)
  linarith only [h2, h3]

theorem edge_le (u : ℕ) {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 16) :
    (edge u a : ℝ) ≤ 10000000 * root u ^ 3 *
      (if Legal u a then wt (child u a) else 0) := by
  by_cases h : Legal u a
  · have hp := root_pos (odd_child ha h).pos
    rw [edge, ite_eq_left (show 2^a * u % 3 = 1 ∧ ¬3 ∣ child u a from h), ite_eq_left h,
      Nat.cast_mul, wt, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (edge_discount ha hb h) (Nat.cast_nonneg _)
  · rw [edge, ite_eq_right (show ¬(2^a * u % 3 = 1 ∧ ¬3 ∣ child u a) from h), ite_eq_right h,
      mul_zero, Nat.cast_zero]

theorem expand {u : ℕ} (hu : 0 < u) :
    1.01 * wt u ≤ ∑ i ∈ range 16,
      if Legal u (i+1) then wt (child u (i+1)) else 0 := by
  have hp := root_pos hu
  have h := table u
  have ht : 101 * 10000000 * (val u : ℝ) ≤ 100 * ∑ i ∈ range 16, (edge u (i+1) : ℝ) := by
    exact_mod_cast h
  have he : (∑ i ∈ range 16, (edge u (i+1) : ℝ)) ≤ 10000000 * root u ^ 3 *
      ∑ i ∈ range 16, if Legal u (i+1) then wt (child u (i+1)) else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => edge_le u (by omega) ?_
    exact mem_range.mp hi
  rw [wt, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [he, ht]

end FourRoute.Ten.Tree
end
