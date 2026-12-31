module
public import D37DeltaBloomSet12Run0
public import D37DeltaBloomSet12Run840
public import D37DeltaBloomSet12Run1680
public import D37DeltaBloomSet12Run2520
public import D37DeltaBloomSet12Run3360
public import D37DeltaBloomSet12Run4200
public import D37DeltaBloomSet12Run5040
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet12Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q12Rows : Lite.pack q12.test 1433 5550 = true :=
  (Ladder.pair (f:=q12.test) (a:=1433) (b:=4793) (n:=3360) (m:=2190) rfl (Ladder.pair (f:=q12.test) (a:=1433) (b:=3113) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q12.test) (a:=1433) (b:=2273) (n:=840) (m:=840) rfl q12Page0 q12Page840) (Ladder.pair (f:=q12.test) (a:=3113) (b:=3953) (n:=840) (m:=840) rfl q12Page1680 q12Page2520)) (Ladder.pair (f:=q12.test) (a:=4793) (b:=6473) (n:=1680) (m:=510) rfl (Ladder.pair (f:=q12.test) (a:=4793) (b:=5633) (n:=840) (m:=840) rfl q12Page3360 q12Page4200) q12Page5040))
theorem q12Ready : q12.Ready (Slim.ledger.coarse 12) (Slim.ledger.top 12) :=
  ⟨shortSound,q12Anchor,q12Rows,by decide⟩

#print axioms q12Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
