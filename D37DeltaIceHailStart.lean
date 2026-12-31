module
public import D37DeltaIceHailTicket0
public import D37DeltaIceHailTicket540
public import D37DeltaIceHailTicket1080
public import D37DeltaIceHailTicket1620

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hail
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem entries : Lite.pack entry 0 1627 = true :=
  (Ladder.pair (f:=entry) (a:=0) (b:=1080) (n:=1080) (m:=547) rfl (Ladder.pair (f:=entry) (a:=0) (b:=540) (n:=540) (m:=540) rfl Ticket0Entry Ticket540Entry) (Ladder.pair (f:=entry) (a:=1080) (b:=1620) (n:=540) (m:=7) rfl Ticket1080Entry Ticket1620Entry))

#print axioms entries
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
