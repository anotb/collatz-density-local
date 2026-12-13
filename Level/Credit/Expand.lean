module

public import Level.Credit.Table
public import Level.Family.Layer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lifting the ten-trit inequality to the inverse tree

At a vertex congruent to 2 modulo 3 only odd exponents contribute.
At a vertex congruent to 1, remove the first doubling and use the
same table. The coefficients for even exponents pay for this change.
-/

@[expose] public section
namespace FourRoute.Ten.Credit
open Finset
open FourRoute.Ten.Tree (child Legal relation odd_child)

private theorem odd_test {u : ℕ} (hu : u % 3 = 2) (k : ℕ) :
    2 ^ (2*k+1) * u % 3 = 1 := by
  induction k with
  | zero => rw [Nat.mul_mod, hu]; rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2+(2*k+1) by omega, pow_add, mul_assoc, Nat.mul_mod, ih]
    rfl

private theorem child_mod {x y : ℕ} (h : x % 177147 = y % 177147) (hy : y % 3 = 1) :
    val ((x-1)/3) = val ((y-1)/3) := by
  have e := congrArg (· % 3) h
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 177147)] at e
  rw [show (x-1)/3 = x/3 by omega, show (y-1)/3 = y/3 by omega]
  apply val_mod
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  exact congrArg (· / 3) h

private theorem score_mod {u : ℕ} (hu : u % 3 = 2) (k : ℕ) :
    score (u % 177147) k = score u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (2^(2*k+1) * (u % 177147)) % 177147 = (2^(2*k+1) * u) % 177147 := by
      rw [Nat.mul_mod (2^(2*k+1)) (u % 177147), Nat.mod_mod, ← Nat.mul_mod]
    rw [score, score, ih, child_mod h (odd_test hu k)]

private theorem residue {i : ℕ} (hi : i < 59049) :
    10059000000000 * val (3*i+2) ≤ score (3*i+2) 8 := by
  have h := checked_row (j := i / 2187) (i := i % 2187 / 27) (k := i % 2187 % 27)
    (by omega) (by omega) (by omega)
  rwa [Nat.add_assoc, Nat.div_add_mod, Nat.div_add_mod] at h

private theorem odd_row {u : ℕ} (hu : u % 3 = 2) :
    10059000000000 * val u ≤ score u 8 := by
  have h := residue (i := u % 177147 / 3) (by omega)
  rwa [show 3 * (u % 177147 / 3) + 2 = u % 177147 by omega,
    val_mod (Nat.mod_mod_of_dvd u (by decide : 59049 ∣ 177147)), score_mod hu] at h

private def edge (u a : ℕ) : ℕ :=
  if Legal u a then coeff a * val (child u a) else 0

private theorem include_edge {u a : ℕ} (h : 2 ^ a * u % 3 = 1) :
    edge u a = coeff a * val (child u a) := by
  unfold edge
  by_cases ht : 3 ∣ child u a
  · rw [val_zero ht, mul_zero, ite_self]
  · exact ite_eq_left ⟨h,ht⟩

private theorem odd_edges {u : ℕ} (hu : u % 3 = 2) (k : ℕ) :
    score u k ≤ ∑ i ∈ range (2*k), edge u (i+1) := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    rw [score, show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, sum_range_succ,
      include_edge (odd_test hu k)]
    exact (Nat.add_le_add_right ih _).trans (Nat.le_add_right _ _)

private theorem even_edges {u k : ℕ} (hu : u % 3 = 1) (hk : k ≤ 8) :
    56123 * score (2*u) k ≤ 100000 * ∑ i ∈ range (2*k), edge u (i+1) := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    have hp := odd_test (u := 2*u) (by omega) k
    have he : 2^(2*k+1) * (2*u) = 2^(2*k+1+1) * u := by
      rw [pow_succ 2 (2*k+1), mul_assoc]
    rw [he] at hp
    rw [score, he, show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, sum_range_succ,
      include_edge hp, Nat.mul_add, Nat.mul_add 100000]
    refine Nat.add_le_add ((ih (by omega)).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))) ?_
    rw [← Nat.mul_assoc, coeff_even (by omega), Nat.mul_assoc]
    exact Nat.le_refl _

private theorem table {u : ℕ} (hu : ¬3 ∣ u) :
    10059000000000 * val u ≤ ∑ i ∈ range 16, edge u (i+1) := by
  rcases (show u % 3 = 1 ∨ u % 3 = 2 by omega) with h | h
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 100000)
    rw [Nat.mul_left_comm, val_double h, Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left _ (odd_row (u := 2*u) (by omega))).trans
      (even_edges (k := 8) h (by decide))
  · exact (odd_row h).trans (odd_edges h 8)

noncomputable def root (x : ℕ) : ℝ := (x : ℝ) ^ (((6 : ℕ) : ℝ)⁻¹)
noncomputable def wt (x : ℕ) : ℝ := val x / root x ^ 5

theorem root_nonneg (x : ℕ) : 0 ≤ root x := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem root_pos {x : ℕ} (hx : 0 < x) : 0 < root x :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hx) _

theorem root_pow (x : ℕ) : root x ^ 6 = x :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)

theorem root_fifth (x : ℕ) : (root x ^ 5) ^ 6 = (x : ℝ) ^ 5 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, root_pow]

theorem wt_nonneg (x : ℕ) : 0 ≤ wt x :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (root_nonneg x) _)

private theorem discount {u a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 16) (h : Legal u a) :
    (coeff a : ℝ) * root (child u a) ^ 5 ≤ 10 ^ 13 * root u ^ 5 := by
  have hn : (coeff a : ℝ) ^ 6 * 2 ^ (5 * a) ≤ 243 * 10 ^ 78 := by
    exact_mod_cast coeff_le ha hb
  have hy : 3 * (child u a : ℝ) ≤ 2 ^ a * (u : ℝ) := by
    exact_mod_cast (Nat.le_succ (3 * child u a)).trans (relation h).le
  have hu := root_nonneg u
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
  rw [mul_pow, mul_pow, root_fifth, root_fifth]
  have h1 := pow_le_pow_left₀ (by positivity) hy 5
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm a 5] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg (coeff a) (α := ℝ)) 6)
  have h3 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (u : ℝ) ^ 5)
  linarith only [h2, h3]

private theorem edge_le (u : ℕ) {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 16) :
    (edge u a : ℝ) ≤ 10 ^ 13 * root u ^ 5 *
      (if Legal u a then wt (child u a) else 0) := by
  by_cases h : Legal u a
  · have hp := root_pos (odd_child ha h).pos
    rw [edge, ite_eq_left h, ite_eq_left h, Nat.cast_mul, wt, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (discount ha hb h) (Nat.cast_nonneg _)
  · rw [edge, ite_eq_right h, ite_eq_right h, mul_zero, Nat.cast_zero]

theorem expand {u : ℕ} (hu : 0 < u) (h3 : ¬3 ∣ u) :
    1.0059 * wt u ≤ ∑ i ∈ range 16,
      if Legal u (i+1) then wt (child u (i+1)) else 0 := by
  have hp := root_pos hu
  have ht : 10059000000000 * (val u : ℝ) ≤ ∑ i ∈ range 16, (edge u (i+1) : ℝ) := by
    exact_mod_cast table h3
  have he : (∑ i ∈ range 16, (edge u (i+1) : ℝ)) ≤ 10 ^ 13 * root u ^ 5 *
      ∑ i ∈ range 16, if Legal u (i+1) then wt (child u (i+1)) else 0 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => edge_le u (by omega) (mem_range.mp hi)
  rw [wt, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [he, ht]

end FourRoute.Ten.Credit
end
