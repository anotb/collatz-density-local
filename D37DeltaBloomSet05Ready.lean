module
public import D37DeltaBloomSet05Run0
public import D37DeltaBloomSet05Run840
public import D37DeltaBloomSet05Run1680
public import D37DeltaBloomSet05Run2520
public import D37DeltaBloomSet05Run3360
public import D37DeltaBloomSet05Run4200
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet05Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q05Rows : Lite.pack q05.test 1687 4271 = true :=
  (Ladder.pair (f:=q05.test) (a:=1687) (b:=5047) (n:=3360) (m:=911) rfl (Ladder.pair (f:=q05.test) (a:=1687) (b:=3367) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q05.test) (a:=1687) (b:=2527) (n:=840) (m:=840) rfl q05Page0 q05Page840) (Ladder.pair (f:=q05.test) (a:=3367) (b:=4207) (n:=840) (m:=840) rfl q05Page1680 q05Page2520)) (Ladder.pair (f:=q05.test) (a:=5047) (b:=5887) (n:=840) (m:=71) rfl q05Page3360 q05Page4200))
theorem q05Ready : q05.Ready (Slim.ledger.coarse 5) (Slim.ledger.top 5) :=
  ⟨shortSound,q05Anchor,q05Rows,by decide⟩

#print axioms q05Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
