module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group C -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell4at10 : Covered 0 4 10 :=
  audited 0 4 10 7 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell5at10 : Covered 0 5 10 :=
  audited 0 5 10 7 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell3at9 : Covered 0 3 9 :=
  audited 0 3 9 7 0 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
