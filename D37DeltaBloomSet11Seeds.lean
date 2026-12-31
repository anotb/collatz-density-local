module
public import D37DeltaBloomSet11Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q11AnchorAt0 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 0 96 = true := by decide +kernel
theorem q11AnchorAt96 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 96 96 = true := by decide +kernel
theorem q11AnchorAt192 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 192 96 = true := by decide +kernel
theorem q11AnchorAt288 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 288 96 = true := by decide +kernel
theorem q11AnchorAt384 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 384 96 = true := by decide +kernel
theorem q11AnchorAt480 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 480 96 = true := by decide +kernel
theorem q11AnchorAt576 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 576 96 = true := by decide +kernel
theorem q11AnchorAt672 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 672 96 = true := by decide +kernel
theorem q11AnchorAt768 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 768 96 = true := by decide +kernel
theorem q11AnchorAt864 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 864 96 = true := by decide +kernel
theorem q11AnchorAt960 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 960 96 = true := by decide +kernel
theorem q11AnchorAt1056 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 1056 96 = true := by decide +kernel
theorem q11AnchorAt1152 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 1152 96 = true := by decide +kernel
theorem q11AnchorAt1248 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 1248 96 = true := by decide +kernel
theorem q11AnchorAt1344 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 1344 96 = true := by decide +kernel
theorem q11AnchorAt1440 : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 1440 51 = true := by decide +kernel

theorem q11Anchor : Lite.pack (q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11)) 0 1491 = true :=
  (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=0) (b:=768) (n:=768) (m:=723) rfl (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q11AnchorAt0 q11AnchorAt96) (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q11AnchorAt192 q11AnchorAt288)) (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q11AnchorAt384 q11AnchorAt480) (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q11AnchorAt576 q11AnchorAt672))) (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=768) (b:=1152) (n:=384) (m:=339) rfl (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q11AnchorAt768 q11AnchorAt864) (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q11AnchorAt960 q11AnchorAt1056)) (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=1152) (b:=1344) (n:=192) (m:=147) rfl (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q11AnchorAt1152 q11AnchorAt1248) (Ladder.pair (f:=(q11.anchor (Slim.ledger.coarse 11) (Slim.ledger.top 11))) (a:=1344) (b:=1440) (n:=96) (m:=51) rfl q11AnchorAt1344 q11AnchorAt1440))))

#print axioms q11Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
