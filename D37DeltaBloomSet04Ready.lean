module
public import D37DeltaBloomSet04Run0
public import D37DeltaBloomSet04Run840
public import D37DeltaBloomSet04Run1680
public import D37DeltaBloomSet04Run2520
public import D37DeltaBloomSet04Run3360
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet04Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q04Rows : Lite.pack q04.test 1654 3973 = true :=
  (Ladder.pair (f:=q04.test) (a:=1654) (b:=5014) (n:=3360) (m:=613) rfl (Ladder.pair (f:=q04.test) (a:=1654) (b:=3334) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q04.test) (a:=1654) (b:=2494) (n:=840) (m:=840) rfl q04Page0 q04Page840) (Ladder.pair (f:=q04.test) (a:=3334) (b:=4174) (n:=840) (m:=840) rfl q04Page1680 q04Page2520)) q04Page3360)
theorem q04Ready : q04.Ready (Slim.ledger.coarse 4) (Slim.ledger.top 4) :=
  ⟨shortSound,q04Anchor,q04Rows,by decide⟩

#print axioms q04Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
