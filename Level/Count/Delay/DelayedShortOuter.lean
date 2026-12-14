module

public import Level.Count.Delay.DelayedShortAudit

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

set_option maxRecDepth 16384

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell8at6 : Covered 41 8 6 :=
  audited 41 8 6 2 12 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell9at6 : Covered 41 9 6 :=
  audited 41 9 6 2 9 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell5at5 : Covered 41 5 5 :=
  audited 41 5 5 2 9 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell6at5 : Covered 41 6 5 :=
  audited 41 6 5 2 6 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell7at5 : Covered 41 7 5 :=
  audited 41 7 5 2 6 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell4at4 : Covered 41 4 4 :=
  audited 41 4 4 1 6 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell5at4 : Covered 41 5 4 :=
  audited 41 5 4 1 5 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell6at4 : Covered 41 6 4 :=
  audited 41 6 4 1 4 (by decide +kernel)

set_option maxHeartbeats 100000000 in
-- Evaluate each signed degree through the terminal update for this interval.
theorem cell7at4 : Covered 41 7 4 :=
  audited 41 7 4 1 3 (by decide +kernel)

end CollatzLocal.Narrow.Delayed.Short
end
