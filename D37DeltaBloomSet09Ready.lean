module
public import D37DeltaBloomSet09Run0
public import D37DeltaBloomSet09Run840
public import D37DeltaBloomSet09Run1680
public import D37DeltaBloomSet09Run2520
public import D37DeltaBloomSet09Run3360
public import D37DeltaBloomSet09Run4200
public import D37DeltaBloomSet09Run5040
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet09Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q09Rows : Lite.pack q09.test 1569 5241 = true :=
  (Ladder.pair (f:=q09.test) (a:=1569) (b:=4929) (n:=3360) (m:=1881) rfl (Ladder.pair (f:=q09.test) (a:=1569) (b:=3249) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q09.test) (a:=1569) (b:=2409) (n:=840) (m:=840) rfl q09Page0 q09Page840) (Ladder.pair (f:=q09.test) (a:=3249) (b:=4089) (n:=840) (m:=840) rfl q09Page1680 q09Page2520)) (Ladder.pair (f:=q09.test) (a:=4929) (b:=6609) (n:=1680) (m:=201) rfl (Ladder.pair (f:=q09.test) (a:=4929) (b:=5769) (n:=840) (m:=840) rfl q09Page3360 q09Page4200) q09Page5040))
theorem q09Ready : q09.Ready (Slim.ledger.coarse 9) (Slim.ledger.top 9) :=
  ⟨shortSound,q09Anchor,q09Rows,by decide⟩

#print axioms q09Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
