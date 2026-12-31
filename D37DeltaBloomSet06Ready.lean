module
public import D37DeltaBloomSet06Run0
public import D37DeltaBloomSet06Run840
public import D37DeltaBloomSet06Run1680
public import D37DeltaBloomSet06Run2520
public import D37DeltaBloomSet06Run3360
public import D37DeltaBloomSet06Run4200
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet06Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q06Rows : Lite.pack q06.test 1674 4583 = true :=
  (Ladder.pair (f:=q06.test) (a:=1674) (b:=5034) (n:=3360) (m:=1223) rfl (Ladder.pair (f:=q06.test) (a:=1674) (b:=3354) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q06.test) (a:=1674) (b:=2514) (n:=840) (m:=840) rfl q06Page0 q06Page840) (Ladder.pair (f:=q06.test) (a:=3354) (b:=4194) (n:=840) (m:=840) rfl q06Page1680 q06Page2520)) (Ladder.pair (f:=q06.test) (a:=5034) (b:=5874) (n:=840) (m:=383) rfl q06Page3360 q06Page4200))
theorem q06Ready : q06.Ready (Slim.ledger.coarse 6) (Slim.ledger.top 6) :=
  ⟨shortSound,q06Anchor,q06Rows,by decide⟩

#print axioms q06Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
