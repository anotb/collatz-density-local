module
public import D37DeltaBloomSet13Run0
public import D37DeltaBloomSet13Run840
public import D37DeltaBloomSet13Run1680
public import D37DeltaBloomSet13Run2520
public import D37DeltaBloomSet13Run3360
public import D37DeltaBloomSet13Run4200
public import D37DeltaBloomSet13Run5040
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet13Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q13Rows : Lite.pack q13.test 1417 5578 = true :=
  (Ladder.pair (f:=q13.test) (a:=1417) (b:=4777) (n:=3360) (m:=2218) rfl (Ladder.pair (f:=q13.test) (a:=1417) (b:=3097) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q13.test) (a:=1417) (b:=2257) (n:=840) (m:=840) rfl q13Page0 q13Page840) (Ladder.pair (f:=q13.test) (a:=3097) (b:=3937) (n:=840) (m:=840) rfl q13Page1680 q13Page2520)) (Ladder.pair (f:=q13.test) (a:=4777) (b:=6457) (n:=1680) (m:=538) rfl (Ladder.pair (f:=q13.test) (a:=4777) (b:=5617) (n:=840) (m:=840) rfl q13Page3360 q13Page4200) q13Page5040))
theorem q13Ready : q13.Ready (Slim.ledger.coarse 13) (Slim.ledger.top 13) :=
  ⟨shortSound,q13Anchor,q13Rows,by decide⟩

#print axioms q13Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
