module
public import D37PoolBasic
public import Level.Five.GateBatchDigits
public import Mathlib.Data.Nat.Choose.Sum

/-! A horizontal and a vertical recursion for exact binomial sums. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open _root_.CollatzLocal.PoolRaw Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem fact_eq (k : ℕ) : fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fact,Nat.factorial_succ,ih]

theorem falling_eq (n k : ℕ) : falling n k = n.descFactorial k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [falling,Nat.descFactorial_succ,ih]

theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  rw [bin,falling_eq,fact_eq,← Nat.choose_eq_descFactorial_div_factorial]

theorem next_eq {n j : ℕ} (h : j ≤ n) :
    nextVal n j (n.choose j) = (n+1).choose j := by
  rw [nextVal,Nat.choose_mul_succ_eq,Nat.mul_div_cancel _ (by omega)]

theorem across_eq (n j h : ℕ) :
    across n j (n.choose j) h = ∑ i ∈ range h, n.choose (j+i) := by
  induction h generalizing j with
  | zero => simp [across]
  | succ h ih =>
    rw [across,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega),
      ih,sum_range_succ',Nat.add_zero,add_comm (n.choose j)]
    refine congrArg (· + n.choose j) (sum_congr rfl fun i _ => ?_)
    rw [show j+1+i=j+(i+1) by omega]

#print axioms bin_eq
#print axioms next_eq
#print axioms across_eq
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
