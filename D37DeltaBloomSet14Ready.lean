module
public import D37DeltaBloomSet14Run0
public import D37DeltaBloomSet14Run840
public import D37DeltaBloomSet14Run1680
public import D37DeltaBloomSet14Run2520
public import D37DeltaBloomSet14Run3360
public import D37DeltaBloomSet14Run4200
public import D37DeltaBloomSet14Run5040
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet14Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q14Rows : Lite.pack q14.test 1396 5620 = true :=
  (Ladder.pair (f:=q14.test) (a:=1396) (b:=4756) (n:=3360) (m:=2260) rfl (Ladder.pair (f:=q14.test) (a:=1396) (b:=3076) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q14.test) (a:=1396) (b:=2236) (n:=840) (m:=840) rfl q14Page0 q14Page840) (Ladder.pair (f:=q14.test) (a:=3076) (b:=3916) (n:=840) (m:=840) rfl q14Page1680 q14Page2520)) (Ladder.pair (f:=q14.test) (a:=4756) (b:=6436) (n:=1680) (m:=580) rfl (Ladder.pair (f:=q14.test) (a:=4756) (b:=5596) (n:=840) (m:=840) rfl q14Page3360 q14Page4200) q14Page5040))
theorem q14Ready : q14.Ready (Slim.ledger.coarse 14) (Slim.ledger.top 14) :=
  ⟨shortSound,q14Anchor,q14Rows,by decide⟩

#print axioms q14Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
