module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group G -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell8at8 : Covered 0 8 8 :=
  audited 0 8 8 4 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell9at8 : Covered 0 9 8 :=
  audited 0 9 8 4 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell10at8 : Covered 0 10 8 :=
  audited 0 10 8 4 0 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
