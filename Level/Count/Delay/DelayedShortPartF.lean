module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group F -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell5at8 : Covered 0 5 8 :=
  audited 0 5 8 5 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell6at8 : Covered 0 6 8 :=
  audited 0 6 8 5 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell7at8 : Covered 0 7 8 :=
  audited 0 7 8 5 0 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
