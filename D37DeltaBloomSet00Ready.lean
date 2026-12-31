module
public import D37DeltaBloomSet00Run0
public import D37DeltaBloomSet00Run840
public import D37DeltaBloomSet00Run1680
public import D37DeltaBloomShortWires
public import D37DeltaBloomSet00Seeds

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q00Rows : Lite.pack q00.test 1478 2289 = true :=
  (Ladder.pair (f:=q00.test) (a:=1478) (b:=3158) (n:=1680) (m:=609) rfl (Ladder.pair (f:=q00.test) (a:=1478) (b:=2318) (n:=840) (m:=840) rfl q00Page0 q00Page840) q00Page1680)
theorem q00Ready : q00.Ready (Slim.ledger.coarse 0) (Slim.ledger.top 0) :=
  ⟨shortSound,q00Anchor,q00Rows,by decide⟩

#print axioms q00Ready
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
