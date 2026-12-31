module
public import D37DeltaBloomSet07Run0
public import D37DeltaBloomSet07Run840
public import D37DeltaBloomSet07Run1680
public import D37DeltaBloomSet07Run2520
public import D37DeltaBloomSet07Run3360
public import D37DeltaBloomSet07Run4200
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet07Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q07Rows : Lite.pack q07.test 1594 4806 = true :=
  (Ladder.pair (f:=q07.test) (a:=1594) (b:=4954) (n:=3360) (m:=1446) rfl (Ladder.pair (f:=q07.test) (a:=1594) (b:=3274) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q07.test) (a:=1594) (b:=2434) (n:=840) (m:=840) rfl q07Page0 q07Page840) (Ladder.pair (f:=q07.test) (a:=3274) (b:=4114) (n:=840) (m:=840) rfl q07Page1680 q07Page2520)) (Ladder.pair (f:=q07.test) (a:=4954) (b:=5794) (n:=840) (m:=606) rfl q07Page3360 q07Page4200))
theorem q07Ready : q07.Ready (Slim.ledger.coarse 7) (Slim.ledger.top 7) :=
  ⟨shortSound,q07Anchor,q07Rows,by decide⟩

#print axioms q07Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
