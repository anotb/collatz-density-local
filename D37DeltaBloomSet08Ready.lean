module
public import D37DeltaBloomSet08Run0
public import D37DeltaBloomSet08Run840
public import D37DeltaBloomSet08Run1680
public import D37DeltaBloomSet08Run2520
public import D37DeltaBloomSet08Run3360
public import D37DeltaBloomSet08Run4200
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet08Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q08Rows : Lite.pack q08.test 1612 5021 = true :=
  (Ladder.pair (f:=q08.test) (a:=1612) (b:=4972) (n:=3360) (m:=1661) rfl (Ladder.pair (f:=q08.test) (a:=1612) (b:=3292) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q08.test) (a:=1612) (b:=2452) (n:=840) (m:=840) rfl q08Page0 q08Page840) (Ladder.pair (f:=q08.test) (a:=3292) (b:=4132) (n:=840) (m:=840) rfl q08Page1680 q08Page2520)) (Ladder.pair (f:=q08.test) (a:=4972) (b:=5812) (n:=840) (m:=821) rfl q08Page3360 q08Page4200))
theorem q08Ready : q08.Ready (Slim.ledger.coarse 8) (Slim.ledger.top 8) :=
  ⟨shortSound,q08Anchor,q08Rows,by decide⟩

#print axioms q08Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
