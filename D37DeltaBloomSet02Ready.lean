module
public import D37DeltaBloomSet02Run0
public import D37DeltaBloomSet02Run840
public import D37DeltaBloomSet02Run1680
public import D37DeltaBloomSet02Run2520
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet02Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q02Rows : Lite.pack q02.test 1657 3266 = true :=
  (Ladder.pair (f:=q02.test) (a:=1657) (b:=3337) (n:=1680) (m:=1586) rfl (Ladder.pair (f:=q02.test) (a:=1657) (b:=2497) (n:=840) (m:=840) rfl q02Page0 q02Page840) (Ladder.pair (f:=q02.test) (a:=3337) (b:=4177) (n:=840) (m:=746) rfl q02Page1680 q02Page2520))
theorem q02Ready : q02.Ready (Slim.ledger.coarse 2) (Slim.ledger.top 2) :=
  ⟨shortSound,q02Anchor,q02Rows,by decide⟩

#print axioms q02Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
