module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group B -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell3at11 : Covered 0 3 11 :=
  audited 0 3 11 9 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell2at10 : Covered 0 2 10 :=
  audited 0 2 10 8 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell3at10 : Covered 0 3 10 :=
  audited 0 3 10 8 0 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
