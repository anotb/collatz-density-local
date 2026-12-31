module
public import D37DeltaBloomSet17Run0
public import D37DeltaBloomSet17Run840
public import D37DeltaBloomSet17Run1680
public import D37DeltaBloomSet17Run2520
public import D37DeltaBloomSet17Run3360
public import D37DeltaBloomSet17Run4200
public import D37DeltaBloomSet17Run5040
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet17Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q17Rows : Lite.pack q17.test 1334 5734 = true :=
  (Ladder.pair (f:=q17.test) (a:=1334) (b:=4694) (n:=3360) (m:=2374) rfl (Ladder.pair (f:=q17.test) (a:=1334) (b:=3014) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q17.test) (a:=1334) (b:=2174) (n:=840) (m:=840) rfl q17Page0 q17Page840) (Ladder.pair (f:=q17.test) (a:=3014) (b:=3854) (n:=840) (m:=840) rfl q17Page1680 q17Page2520)) (Ladder.pair (f:=q17.test) (a:=4694) (b:=6374) (n:=1680) (m:=694) rfl (Ladder.pair (f:=q17.test) (a:=4694) (b:=5534) (n:=840) (m:=840) rfl q17Page3360 q17Page4200) q17Page5040))
theorem q17Ready : q17.Ready (Slim.ledger.coarse 17) (Slim.ledger.top 17) :=
  ⟨shortSound,q17Anchor,q17Rows,by decide⟩

#print axioms q17Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
