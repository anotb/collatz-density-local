module

public import Level.Count.Delay.DelayedShortAudit

/-! # All sixty signed rows in the dyadic cells of group I -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell8at7 : Covered 92 8 7 :=
  audited 92 8 7 3 16 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell9at7 : Covered 92 9 7 :=
  audited 92 9 7 3 16 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell10at7 : Covered 92 10 7 :=
  audited 92 10 7 3 16 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
