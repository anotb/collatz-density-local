module
public import D37DeltaBloomSet10Run0
public import D37DeltaBloomSet10Run840
public import D37DeltaBloomSet10Run1680
public import D37DeltaBloomSet10Run2520
public import D37DeltaBloomSet10Run3360
public import D37DeltaBloomSet10Run4200
public import D37DeltaBloomSet10Run5040
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet10Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q10Rows : Lite.pack q10.test 1523 5407 = true :=
  (Ladder.pair (f:=q10.test) (a:=1523) (b:=4883) (n:=3360) (m:=2047) rfl (Ladder.pair (f:=q10.test) (a:=1523) (b:=3203) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q10.test) (a:=1523) (b:=2363) (n:=840) (m:=840) rfl q10Page0 q10Page840) (Ladder.pair (f:=q10.test) (a:=3203) (b:=4043) (n:=840) (m:=840) rfl q10Page1680 q10Page2520)) (Ladder.pair (f:=q10.test) (a:=4883) (b:=6563) (n:=1680) (m:=367) rfl (Ladder.pair (f:=q10.test) (a:=4883) (b:=5723) (n:=840) (m:=840) rfl q10Page3360 q10Page4200) q10Page5040))
theorem q10Ready : q10.Ready (Slim.ledger.coarse 10) (Slim.ledger.top 10) :=
  ⟨shortSound,q10Anchor,q10Rows,by decide⟩

#print axioms q10Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
