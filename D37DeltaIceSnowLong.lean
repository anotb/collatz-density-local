module
public import D37DeltaIceSnowE0
public import D37DeltaIceSnowE900
public import D37DeltaIceSnowE1800
public import D37DeltaIceSnowE2700
public import D37DeltaIceSnowE3600
public import D37DeltaIceSnowE4500
public import D37DeltaIceSnowE5400
public import D37DeltaIceSnowE6300
public import D37DeltaIceSnowE7200
public import D37DeltaIceSnowE8100
public import D37DeltaIceSnowE9000
public import D37DeltaIceSnowE9900

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Snow
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem longRows : Lite.pack L18Row 1710 10153 = true :=
  (Ladder.pair (f:=L18Row) (a:=1710) (b:=7110) (n:=5400) (m:=4753) rfl (Ladder.pair (f:=L18Row) (a:=1710) (b:=4410) (n:=2700) (m:=2700) rfl (Ladder.pair (f:=L18Row) (a:=1710) (b:=2610) (n:=900) (m:=1800) rfl E0Core (Ladder.pair (f:=L18Row) (a:=2610) (b:=3510) (n:=900) (m:=900) rfl E900Core E1800Core)) (Ladder.pair (f:=L18Row) (a:=4410) (b:=5310) (n:=900) (m:=1800) rfl E2700Core (Ladder.pair (f:=L18Row) (a:=5310) (b:=6210) (n:=900) (m:=900) rfl E3600Core E4500Core))) (Ladder.pair (f:=L18Row) (a:=7110) (b:=9810) (n:=2700) (m:=2053) rfl (Ladder.pair (f:=L18Row) (a:=7110) (b:=8010) (n:=900) (m:=1800) rfl E5400Core (Ladder.pair (f:=L18Row) (a:=8010) (b:=8910) (n:=900) (m:=900) rfl E6300Core E7200Core)) (Ladder.pair (f:=L18Row) (a:=9810) (b:=10710) (n:=900) (m:=1153) rfl E8100Core (Ladder.pair (f:=L18Row) (a:=10710) (b:=11610) (n:=900) (m:=253) rfl E9000Core E9900Core))))

#print axioms longRows
end CollatzLocal.Narrow.DensityRoute.Port.Snow
end
