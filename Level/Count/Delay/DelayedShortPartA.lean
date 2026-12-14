module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group A -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell1at12 : Covered 0 1 12 :=
  audited 0 1 12 11 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell1at11 : Covered 0 1 11 :=
  audited 0 1 11 10 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell2at11 : Covered 0 2 11 :=
  audited 0 2 11 9 0 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
