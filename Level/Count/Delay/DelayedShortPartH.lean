module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group H -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell11at8 : Covered 0 11 8 :=
  audited 0 11 8 4 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell6at7 : Covered 0 6 7 :=
  audited 0 6 7 4 0 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell7at7 : Covered 0 7 7 :=
  audited 0 7 7 4 0 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
