module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group E -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell7at9 : Covered 0 7 9 :=
  audited 0 7 9 6 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell8at9 : Covered 0 8 9 :=
  audited 0 8 9 5 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell9at9 : Covered 0 9 9 :=
  audited 0 9 9 5 0 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
