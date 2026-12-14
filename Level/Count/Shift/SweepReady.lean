module

public import Level.Count.Shift.SweepLaw
public import Level.Count.Forecast.BudgetLayout

/-!
# The terminal entropy law for every receiver set

The two short headers control the active comparisons, and the adaptive
layout gives the preliminary comparisons along a single trajectory.
-/

@[expose] public section
namespace CollatzLocal.Narrow

theorem sweepLaw (G : Finset ℕ) : SweepLaw G :=
  Sweep.sweepLaw_of_layouts Compact.full91 Compact.full60 longLayout G

end CollatzLocal.Narrow
end
