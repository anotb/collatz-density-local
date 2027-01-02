module
public import SpanHarvestE0
public import SpanHarvestE420
public import SpanHarvestE840
public import SpanHarvestE1260
public import SpanHarvestE1680
public import SpanHarvestE2100
public import SpanHarvestE2520
public import SpanHarvestE2940
public import SpanHarvestE3360
public import SpanHarvestE3780
public import SpanHarvestE4200
public import SpanHarvestE4620
public import SpanHarvestE5040
public import SpanHarvestE5460
public import SpanHarvestE5880
public import SpanHarvestE6300
public import SpanHarvestE6720

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem rows : Lite.pack row 1615 7130 = true :=
  (Ladder.pair (f:=row) (a:=1615) (b:=4975) (n:=3360) (m:=3770) rfl (Ladder.pair (f:=row) (a:=1615) (b:=3295) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=row) (a:=1615) (b:=2455) (n:=840) (m:=840) rfl (Ladder.pair (f:=row) (a:=1615) (b:=2035) (n:=420) (m:=420) rfl E0Core E420Core) (Ladder.pair (f:=row) (a:=2455) (b:=2875) (n:=420) (m:=420) rfl E840Core E1260Core)) (Ladder.pair (f:=row) (a:=3295) (b:=4135) (n:=840) (m:=840) rfl (Ladder.pair (f:=row) (a:=3295) (b:=3715) (n:=420) (m:=420) rfl E1680Core E2100Core) (Ladder.pair (f:=row) (a:=4135) (b:=4555) (n:=420) (m:=420) rfl E2520Core E2940Core))) (Ladder.pair (f:=row) (a:=4975) (b:=6655) (n:=1680) (m:=2090) rfl (Ladder.pair (f:=row) (a:=4975) (b:=5815) (n:=840) (m:=840) rfl (Ladder.pair (f:=row) (a:=4975) (b:=5395) (n:=420) (m:=420) rfl E3360Core E3780Core) (Ladder.pair (f:=row) (a:=5815) (b:=6235) (n:=420) (m:=420) rfl E4200Core E4620Core)) (Ladder.pair (f:=row) (a:=6655) (b:=7495) (n:=840) (m:=1250) rfl (Ladder.pair (f:=row) (a:=6655) (b:=7075) (n:=420) (m:=420) rfl E5040Core E5460Core) (Ladder.pair (f:=row) (a:=7495) (b:=7915) (n:=420) (m:=830) rfl E5880Core (Ladder.pair (f:=row) (a:=7915) (b:=8335) (n:=420) (m:=410) rfl E6300Core E6720Core)))))

#print axioms rows
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
