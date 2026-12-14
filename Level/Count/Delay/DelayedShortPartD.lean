module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group D -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell4at9 : Covered 0 4 9 :=
  audited 0 4 9 6 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell5at9 : Covered 0 5 9 :=
  audited 0 5 9 6 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell6at9 : Covered 0 6 9 :=
  audited 0 6 9 6 0 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
