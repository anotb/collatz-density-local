module
public import D37DeltaBloomSet01Run0
public import D37DeltaBloomSet01Run840
public import D37DeltaBloomSet01Run1680
public import D37DeltaBloomSet01Run2520
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet01Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q01Rows : Lite.pack q01.test 1657 2946 = true :=
  (Ladder.pair (f:=q01.test) (a:=1657) (b:=3337) (n:=1680) (m:=1266) rfl (Ladder.pair (f:=q01.test) (a:=1657) (b:=2497) (n:=840) (m:=840) rfl q01Page0 q01Page840) (Ladder.pair (f:=q01.test) (a:=3337) (b:=4177) (n:=840) (m:=426) rfl q01Page1680 q01Page2520))
theorem q01Ready : q01.Ready (Slim.ledger.coarse 1) (Slim.ledger.top 1) :=
  ⟨shortSound,q01Anchor,q01Rows,by decide⟩

#print axioms q01Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
