module
public import D37DeltaBloomSet16Run0
public import D37DeltaBloomSet16Run840
public import D37DeltaBloomSet16Run1680
public import D37DeltaBloomSet16Run2520
public import D37DeltaBloomSet16Run3360
public import D37DeltaBloomSet16Run4200
public import D37DeltaBloomSet16Run5040
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet16Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q16Rows : Lite.pack q16.test 1354 5717 = true :=
  (Ladder.pair (f:=q16.test) (a:=1354) (b:=4714) (n:=3360) (m:=2357) rfl (Ladder.pair (f:=q16.test) (a:=1354) (b:=3034) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q16.test) (a:=1354) (b:=2194) (n:=840) (m:=840) rfl q16Page0 q16Page840) (Ladder.pair (f:=q16.test) (a:=3034) (b:=3874) (n:=840) (m:=840) rfl q16Page1680 q16Page2520)) (Ladder.pair (f:=q16.test) (a:=4714) (b:=6394) (n:=1680) (m:=677) rfl (Ladder.pair (f:=q16.test) (a:=4714) (b:=5554) (n:=840) (m:=840) rfl q16Page3360 q16Page4200) q16Page5040))
theorem q16Ready : q16.Ready (Slim.ledger.coarse 16) (Slim.ledger.top 16) :=
  ⟨shortSound,q16Anchor,q16Rows,by decide⟩

#print axioms q16Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
