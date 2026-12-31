module
public import D37DeltaIceHailE0
public import D37DeltaIceHailE900
public import D37DeltaIceHailE1800
public import D37DeltaIceHailE2700
public import D37DeltaIceHailE3600
public import D37DeltaIceHailE4500
public import D37DeltaIceHailE5400
public import D37DeltaIceHailE6300
public import D37DeltaIceHailE7200
public import D37DeltaIceHailE8100
public import D37DeltaIceHailE9000
public import D37DeltaIceHailE9900

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hail
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem longRows : Lite.pack L18Row 1627 9938 = true :=
  (Ladder.pair (f:=L18Row) (a:=1627) (b:=7027) (n:=5400) (m:=4538) rfl (Ladder.pair (f:=L18Row) (a:=1627) (b:=4327) (n:=2700) (m:=2700) rfl (Ladder.pair (f:=L18Row) (a:=1627) (b:=2527) (n:=900) (m:=1800) rfl E0Core (Ladder.pair (f:=L18Row) (a:=2527) (b:=3427) (n:=900) (m:=900) rfl E900Core E1800Core)) (Ladder.pair (f:=L18Row) (a:=4327) (b:=5227) (n:=900) (m:=1800) rfl E2700Core (Ladder.pair (f:=L18Row) (a:=5227) (b:=6127) (n:=900) (m:=900) rfl E3600Core E4500Core))) (Ladder.pair (f:=L18Row) (a:=7027) (b:=9727) (n:=2700) (m:=1838) rfl (Ladder.pair (f:=L18Row) (a:=7027) (b:=7927) (n:=900) (m:=1800) rfl E5400Core (Ladder.pair (f:=L18Row) (a:=7927) (b:=8827) (n:=900) (m:=900) rfl E6300Core E7200Core)) (Ladder.pair (f:=L18Row) (a:=9727) (b:=10627) (n:=900) (m:=938) rfl E8100Core (Ladder.pair (f:=L18Row) (a:=10627) (b:=11527) (n:=900) (m:=38) rfl E9000Core E9900Core))))

#print axioms longRows
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
