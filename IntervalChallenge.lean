/- Copyright 2026 Rahil Banthia. Released under Apache-2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fast convergence in the upper two thirds of a Collatz interval

The time variable counts ordinary iterations, including individual halvings.
Odd departures count just the odd inputs to these iterations. Both bounds
refer to the first visit to one and use the natural logarithm of the start.
-/
@[expose] public section
namespace CollatzInterval
open Finset
open scoped Classical

/-- One ordinary Collatz iteration, with no halvings combined. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Number of odd starts strictly between N/3 and N whose first visit
to one meets both the ordinary and odd departure limits. -/
noncomputable def D (N : ℕ) : ℕ :=
  #{x ∈ range N | N < 3*x ∧ Odd x ∧
    ∃ t ≤ ⌊(10.42818 : ℝ) * Real.log x⌋₊, step^[t] x = 1 ∧
      (∀ i < t, step^[i] x ≠ 1) ∧
      #{i ∈ range t | Odd (step^[i] x)} ≤ ⌊(3.47606 : ℝ) * Real.log x⌋₊}

/-- The lower bounds use N as the denominator of the proportion.
The unrounded inequality holds from N = 4 onward. Natural division
gives the stated floors at every N. -/
theorem fast_count (N : ℕ) :
    (4 ≤ N → N ≤ 2^54604 * D N) ∧
    N / 2^54604 ≤ D N ∧ N / 2^65536 ≤ D N :=
  sorry

/-- The cutoff 4 is sharp for the unrounded bound, since the
open interval (1, 3) contains no odd integer. -/
theorem sharp_cutoff : D 3 = 0 :=
  sorry

end CollatzInterval
end
