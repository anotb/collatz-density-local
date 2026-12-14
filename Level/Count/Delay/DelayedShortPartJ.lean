module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group J -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell11at7 : Covered 92 11 7 :=
  audited 92 11 7 3 16 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell6at6 : Covered 92 6 6 :=
  audited 92 6 6 3 16 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell7at6 : Covered 92 7 6 :=
  audited 92 7 6 3 16 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
