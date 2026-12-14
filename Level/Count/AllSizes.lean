module

public import Level.Count.Main.JoinedCount
public import Level.Count.Power.PowerComplete
public import Level.Count.Power.PowerOuterLower
public import Level.Count.Estimate.TwinClaimSchedule
public import Level.Count.Arc.ArcSweep
public import Level.Count.Delay.Delayed

/-!
# Odd integers reaching 1 within both time limits

The unmarked estimates count the available paths. The last two
estimates control the number of steps on those paths.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset

theorem all_sizes (N : ℕ) :
    ⌊(1 / 2 ^ (414806 : ℕ) : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} :=
  FinishGain.assemble PowerLocal.lower TwinClaim.eight PowerPath.longFamily
    (@PowerGuard.outer39) Trace.arc_cover Delayed.rows N

end CollatzLocal.Narrow
end
