module
public import D37DeltaBloomSet15Run0
public import D37DeltaBloomSet15Run840
public import D37DeltaBloomSet15Run1680
public import D37DeltaBloomSet15Run2520
public import D37DeltaBloomSet15Run3360
public import D37DeltaBloomSet15Run4200
public import D37DeltaBloomSet15Run5040
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet15Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q15Rows : Lite.pack q15.test 1378 5668 = true :=
  (Ladder.pair (f:=q15.test) (a:=1378) (b:=4738) (n:=3360) (m:=2308) rfl (Ladder.pair (f:=q15.test) (a:=1378) (b:=3058) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q15.test) (a:=1378) (b:=2218) (n:=840) (m:=840) rfl q15Page0 q15Page840) (Ladder.pair (f:=q15.test) (a:=3058) (b:=3898) (n:=840) (m:=840) rfl q15Page1680 q15Page2520)) (Ladder.pair (f:=q15.test) (a:=4738) (b:=6418) (n:=1680) (m:=628) rfl (Ladder.pair (f:=q15.test) (a:=4738) (b:=5578) (n:=840) (m:=840) rfl q15Page3360 q15Page4200) q15Page5040))
theorem q15Ready : q15.Ready (Slim.ledger.coarse 15) (Slim.ledger.top 15) :=
  ⟨shortSound,q15Anchor,q15Rows,by decide⟩

#print axioms q15Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
