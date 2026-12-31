module
public import D37DeltaIceHarvestE0
public import D37DeltaIceHarvestE420
public import D37DeltaIceHarvestE840
public import D37DeltaIceHarvestE1260
public import D37DeltaIceHarvestE1680
public import D37DeltaIceHarvestE2100
public import D37DeltaIceHarvestE2520
public import D37DeltaIceHarvestE2940
public import D37DeltaIceHarvestE3360
public import D37DeltaIceHarvestE3780
public import D37DeltaIceHarvestE4200
public import D37DeltaIceHarvestE4620
public import D37DeltaIceHarvestE5040
public import D37DeltaIceHarvestE5460
public import D37DeltaIceHarvestE5880
public import D37DeltaIceHarvestE6300
public import D37DeltaIceHarvestE6720
public import D37DeltaIceHarvestE7140

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem rows : Lite.pack row 1601 7525 = true :=
  (Ladder.pair (f:=row) (a:=1601) (b:=5381) (n:=3780) (m:=3745) rfl (Ladder.pair (f:=row) (a:=1601) (b:=3281) (n:=1680) (m:=2100) rfl (Ladder.pair (f:=row) (a:=1601) (b:=2441) (n:=840) (m:=840) rfl (Ladder.pair (f:=row) (a:=1601) (b:=2021) (n:=420) (m:=420) rfl E0Core E420Core) (Ladder.pair (f:=row) (a:=2441) (b:=2861) (n:=420) (m:=420) rfl E840Core E1260Core)) (Ladder.pair (f:=row) (a:=3281) (b:=4121) (n:=840) (m:=1260) rfl (Ladder.pair (f:=row) (a:=3281) (b:=3701) (n:=420) (m:=420) rfl E1680Core E2100Core) (Ladder.pair (f:=row) (a:=4121) (b:=4541) (n:=420) (m:=840) rfl E2520Core (Ladder.pair (f:=row) (a:=4541) (b:=4961) (n:=420) (m:=420) rfl E2940Core E3360Core)))) (Ladder.pair (f:=row) (a:=5381) (b:=7061) (n:=1680) (m:=2065) rfl (Ladder.pair (f:=row) (a:=5381) (b:=6221) (n:=840) (m:=840) rfl (Ladder.pair (f:=row) (a:=5381) (b:=5801) (n:=420) (m:=420) rfl E3780Core E4200Core) (Ladder.pair (f:=row) (a:=6221) (b:=6641) (n:=420) (m:=420) rfl E4620Core E5040Core)) (Ladder.pair (f:=row) (a:=7061) (b:=7901) (n:=840) (m:=1225) rfl (Ladder.pair (f:=row) (a:=7061) (b:=7481) (n:=420) (m:=420) rfl E5460Core E5880Core) (Ladder.pair (f:=row) (a:=7901) (b:=8321) (n:=420) (m:=805) rfl E6300Core (Ladder.pair (f:=row) (a:=8321) (b:=8741) (n:=420) (m:=385) rfl E6720Core E7140Core)))))

#print axioms rows
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
