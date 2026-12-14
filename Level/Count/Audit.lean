module

import Level.Count.AllSizes

/-! The two maps and deadlines written out at the final exponent. -/

open Finset

#print collatz
#print collatzAccel
#print ReachWithin
#print CollatzLocal.Narrow.all_sizes

#print axioms CollatzLocal.Narrow.PowerLocal.lower
#print axioms CollatzLocal.Narrow.PowerGuard.outer39
#print axioms CollatzLocal.Narrow.PowerPath.longFamily
#print axioms CollatzLocal.Narrow.TwinClaim.eight
#print axioms CollatzLocal.Narrow.Trace.arc_cover
#print axioms CollatzLocal.Narrow.Delayed.rows
#print axioms CollatzLocal.Narrow.FinishGain.denominator
#print axioms CollatzLocal.Narrow.FinishGain.assemble
#print axioms CollatzLocal.Narrow.all_sizes

example (N : ℕ) :
    ⌊(1 / ((2 : ℚ) ^ (414806 : ℕ))) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      (∃ t ≤ ⌊(10.42818 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[t] n = 1) ∧
      ∃ j ≤ ⌊(3.47606 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1))^[j] n = 1} :=
  CollatzLocal.Narrow.all_sizes N
