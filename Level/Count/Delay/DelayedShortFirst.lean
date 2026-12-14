module

public import Level.Count.Delay.DelayedShortAudit

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell0at12 : Covered 0 0 12 :=
  audited 0 0 12 12 0 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
