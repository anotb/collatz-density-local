module

public import Level.Five.PrefixCrestFinal
import Level.Dyadic.Short

/-!
# The short signs with a bound on the chosen mark

Only the translated versions of this particular mark enter the prices.
This lets the unmarked induction use the same packet and swap comparisons.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five Five.Marked Binary
noncomputable section

variable {s u : ℕ} {x : ResidueGroup s} {a : ℤ} {P : ℝ} {f : ℕ → ℂ}

private theorem power_odd (hs : 15 ≤ s) (ha : Odd a) (hb : 2*|a| ≤ (3 : ℤ)^s)
    (hf : Bounded f) (hp : 0 ≤ P)
    (hw : ∀ n j, P * price s n j (a : ResidueGroup s) f ≤ Swap.t ^ j) :
    P * ‖dft s (a : ResidueGroup s) f‖ < 1 := by
  have h0 : ‖packet s 2 0 (a : ResidueGroup s)‖ = 1 := by
    rw [packet, show part 2 0 = {[false, false]} by decide, sum_singleton, AddChar.norm_apply]
  have h2 : ‖packet s 2 2 (a : ResidueGroup s)‖ = 1 := by
    rw [packet, show part 2 2 = {[true, true]} by decide, sum_singleton, AddChar.norm_apply]
  have hq := short_phase s (-a) ha.neg (by rwa [abs_neg])
  rw [Int.cast_neg, neg_mul] at hq
  have ht := short_total s (a : ResidueGroup s)
  rw [totalWeight, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, h0, h2] at ht
  have he := congrArg norm (grouped_before (by omega : 2 < s) (a : ResidueGroup s) hf)
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at he
  have hc : (2 : ℝ)^2 * (P * ‖dft s (a : ResidueGroup s) f‖) ≤
      ∑ j ∈ range (2+1), ‖packet s 2 j (a : ResidueGroup s)‖ * Swap.t ^ j := by
    rw [mul_left_comm, he]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range_succ_iff.mp hj
    have hc := hw 2 j
    rw [price, ite_eq_left (by omega : j < s)] at hc
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, h0, h2, Swap.t] at hc
  linarith only [hc, ht, hq]

theorem power_short (hs : 15 ≤ s) (hu : u ≤ 164) (hx : x = 2^u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2^(u+1)*|a| ≤ (3 : ℤ)^s) (hf : Bounded f) (hp : 0 ≤ P)
    (hw : ∀ n j, P * price s n j x f ≤ Swap.t ^ j) :
    P * ‖dft s x f‖ < 1 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu'
  · rw [pow_zero, one_mul] at hx
    subst x
    exact power_odd hs ha (by simpa using hb) hf hp hw
  have h₁ : 2 ≤ u+1 := by omega
  have hm : 0 < Swap.suffix (u+1) :=
    lt_of_lt_of_le (by decide : 0 < 2) (Swap.suffix_bounds h₁).1
  have hn := Nat.sub_add_cancel (Swap.suffix_bounds h₁).2
  refine lt_of_le_of_lt ?_ (Swap.cost_lt h₁ (by omega) (Swap.s0_centered hs ha hb))
  refine swap_cost (k := u+1-Swap.suffix (u+1)) hm (by rwa [hn]) ha (by rwa [hn]) hf hp ?_
  intro n j
  exact (hw n j).trans (le_mul_of_one_le_right (pow_pos Weight.t_pos _).le (Swap.one_le_R _))

end
end CollatzLocal.Narrow
end
