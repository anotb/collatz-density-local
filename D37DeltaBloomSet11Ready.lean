module
public import D37DeltaBloomSet11Run0
public import D37DeltaBloomSet11Run840
public import D37DeltaBloomSet11Run1680
public import D37DeltaBloomSet11Run2520
public import D37DeltaBloomSet11Run3360
public import D37DeltaBloomSet11Run4200
public import D37DeltaBloomSet11Run5040
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet11Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q11Rows : Lite.pack q11.test 1491 5508 = true :=
  (Ladder.pair (f:=q11.test) (a:=1491) (b:=4851) (n:=3360) (m:=2148) rfl (Ladder.pair (f:=q11.test) (a:=1491) (b:=3171) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q11.test) (a:=1491) (b:=2331) (n:=840) (m:=840) rfl q11Page0 q11Page840) (Ladder.pair (f:=q11.test) (a:=3171) (b:=4011) (n:=840) (m:=840) rfl q11Page1680 q11Page2520)) (Ladder.pair (f:=q11.test) (a:=4851) (b:=6531) (n:=1680) (m:=468) rfl (Ladder.pair (f:=q11.test) (a:=4851) (b:=5691) (n:=840) (m:=840) rfl q11Page3360 q11Page4200) q11Page5040))
theorem q11Ready : q11.Ready (Slim.ledger.coarse 11) (Slim.ledger.top 11) :=
  ⟨shortSound,q11Anchor,q11Rows,by decide⟩

#print axioms q11Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
