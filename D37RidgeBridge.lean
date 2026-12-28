module
public import D37Meaning
public import D37RidgeComplete
public import D37TrimProfiles
public import D37CuspCompare
public import D37GrantSealed
public import D37SwiftFull

/-! The main count for the open interval. -/
public section
namespace CollatzInterval
open CollatzLocal CollatzLocal.Narrow.DensityRoute.Port
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 700000

/-- A linear lower bound, with no rounding loss, starting at the first
cutoff after the empty band at three. -/
theorem density (N : ℕ) (hN : 4 ≤ N) : N ≤ 2^54604 * D N := by
  rw [agrees]
  exact RidgeCount.full Frugal.Gain.Books.Account.supply Cusp.comparisons Trim.profiles
    (T:=4763) (by decide) (by decide) Fold.Header.Receiver.Swift.full hN

/-- The lower bound with integer division holds at every cutoff. -/
theorem all_cutoffs (N : ℕ) : N / 2^54604 ≤ D N := by
  apply divide
  apply RidgeCount.rounded (P:=54604) (N:=N) (by decide)
  intro hN
  rw [← agrees]
  exact density N hN

/-- The K4 threshold, with the same starts and deadlines. -/
theorem k4 (N : ℕ) : N / 2^65536 ≤ D N := by
  refine (Nat.div_le_div_left ?_ (Nat.two_pow_pos 54604)).trans (all_cutoffs N)
  exact Nat.pow_le_pow_right (by decide) (by decide)

#print axioms density
#print axioms all_cutoffs
#print axioms k4
end CollatzInterval

namespace CollatzLocal
open Finset CollatzPosDens

/-- The same estimate with the ordinary and accelerated tests. -/
theorem localized_density (N : ℕ) :
    ⌊(1 / 2 ^ (54604 : ℕ) : ℚ) * N⌋₊ ≤
    #{x ∈ range N | N < 3*x ∧ Odd x ∧
      ReachWithin collatz 1 x ⌊(10.42818 : ℝ) * Real.log x⌋₊ ∧
      ReachWithin collatzAccel 1 x ⌊(3.47606 : ℝ) * Real.log x⌋₊} :=
  Narrow.DensityRoute.Port.RidgeCount.rounded (P:=54604) (N:=N) (by decide)
    (fun h => by rw [← CollatzInterval.agrees]; exact CollatzInterval.density N h)

#print axioms localized_density
end CollatzLocal
end
