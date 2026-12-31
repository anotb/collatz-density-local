module
public import D37DeltaIceHailPoints

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hail
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem Ticket1620EntryAt1620 : Lite.pack entry 1620 5 = true := by decide +kernel
theorem Ticket1620EntryAt1625 : Lite.pack entry 1625 2 = true := by decide +kernel

theorem Ticket1620Entry : Lite.pack entry 1620 7 = true :=
  (Ladder.pair (f:=entry) (a:=1620) (b:=1625) (n:=5) (m:=2) rfl Ticket1620EntryAt1620 Ticket1620EntryAt1625)

#print axioms Ticket1620Entry
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
