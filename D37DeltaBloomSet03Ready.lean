module
public import D37DeltaBloomSet03Run0
public import D37DeltaBloomSet03Run840
public import D37DeltaBloomSet03Run1680
public import D37DeltaBloomSet03Run2520
public import D37DeltaBloomSet03Run3360
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet03Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q03Rows : Lite.pack q03.test 1733 3677 = true :=
  (Ladder.pair (f:=q03.test) (a:=1733) (b:=5093) (n:=3360) (m:=317) rfl (Ladder.pair (f:=q03.test) (a:=1733) (b:=3413) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q03.test) (a:=1733) (b:=2573) (n:=840) (m:=840) rfl q03Page0 q03Page840) (Ladder.pair (f:=q03.test) (a:=3413) (b:=4253) (n:=840) (m:=840) rfl q03Page1680 q03Page2520)) q03Page3360)
theorem q03Ready : q03.Ready (Slim.ledger.coarse 3) (Slim.ledger.top 3) :=
  ⟨shortSound,q03Anchor,q03Rows,by decide⟩

#print axioms q03Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
