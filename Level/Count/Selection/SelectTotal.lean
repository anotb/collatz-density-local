module

public import Level.Count.Selection.SelectLedger
public import Level.Count.Selection.SelectCells

/-!
# Summing the individual count prices for all 45 binary cuts

Only the final cumulative value enters the integer budget check.
The law of the slope and the pointwise quadratic bounds are separate.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset

def finalCount (j : ℕ) : ℕ := min 2043 (519 + (selectBit j - 1028))

theorem chargeLine_budget :
    ∀ j < 45, 41 * (chargeLine j).multiplier + 5 * (chargeLine j).total (finalCount j + 1)
      ≤ 5 * rawBudget600 j := by decide +kernel

theorem select_count_total {j : ℕ} (hj : j < 45) :
    (chargeLine j).slope * 8.2 + (∑ i ∈ Icc 434 (finalCount j), (chargeLine j).cost i) ≤
      budget600 j :=
  ChargeLine.sum_le _ (by unfold finalCount; omega) (chargeLine_budget j hj)

noncomputable def ChargeLine.credit (r : ChargeLine) (i : ℕ) (b p : ℝ) : ℝ :=
  squareAllowance (r.cost i) (r.slope * (0.751 * p * b))

/-- The largest admissible magnitude when the binomial cap is positive.
At zero binomial probability the mass vanishes, so the clock cap suffices. -/
noncomputable def ChargeLine.limit (r : ChargeLine) (i : ℕ) (b p : ℝ) : ℝ :=
  if 0 < b then √(r.credit i b p / b) / 0.751 else p

theorem chargeLine_limit_nonneg (r : ChargeLine) (i : ℕ) (b : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ r.limit i b p := by
  unfold ChargeLine.limit
  split
  · positivity
  · exact hp

theorem chargeLine_cost {j : ℕ} (hj : j < 45) (i : ℕ) {b p : ℝ}
    (hb : 0 ≤ b) (hp : 0 ≤ p) :
    let r := chargeLine j
    headDual (0.751 * r.limit i b p * √b) (r.slope * (0.751 * p * b)) ≤ r.cost i := by
  let r := chargeLine j
  have hl : 0 ≤ r.slope := by unfold ChargeLine.slope; positivity
  have hc : 0 ≤ r.credit i b p := by
    unfold ChargeLine.credit squareAllowance
    have ht : 0 ≤ r.cost i := chargeLine_nonneg hj i
    split <;> positivity
  have hz := chargeLine_limit_nonneg r i b hp
  refine headDual_le_cost (by positivity) (by positivity) (chargeLine_nonneg hj i) ?_
  change (0.751 * r.limit i b p * √b) ^ 2 ≤ r.credit i b p
  rcases hb.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero, mul_zero, zero_pow two_ne_zero]
    rwa [← h] at hc
  rw [ChargeLine.limit, ite_eq_left h, mul_div_cancel₀ _ (by norm_num : (0.751 : ℝ) ≠ 0),
    mul_pow, Real.sq_sqrt (div_nonneg hc hb), Real.sq_sqrt hb, div_mul_cancel₀ _ h.ne']

end CollatzLocal.Narrow
end
