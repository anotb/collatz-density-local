module
public import D37DeltaBloomSet04Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q04AnchorAt0 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 0 96 = true := by decide +kernel
theorem q04AnchorAt96 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 96 96 = true := by decide +kernel
theorem q04AnchorAt192 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 192 96 = true := by decide +kernel
theorem q04AnchorAt288 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 288 96 = true := by decide +kernel
theorem q04AnchorAt384 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 384 96 = true := by decide +kernel
theorem q04AnchorAt480 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 480 96 = true := by decide +kernel
theorem q04AnchorAt576 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 576 96 = true := by decide +kernel
theorem q04AnchorAt672 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 672 96 = true := by decide +kernel
theorem q04AnchorAt768 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 768 96 = true := by decide +kernel
theorem q04AnchorAt864 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 864 96 = true := by decide +kernel
theorem q04AnchorAt960 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 960 96 = true := by decide +kernel
theorem q04AnchorAt1056 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 1056 96 = true := by decide +kernel
theorem q04AnchorAt1152 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 1152 96 = true := by decide +kernel
theorem q04AnchorAt1248 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 1248 96 = true := by decide +kernel
theorem q04AnchorAt1344 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 1344 96 = true := by decide +kernel
theorem q04AnchorAt1440 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 1440 96 = true := by decide +kernel
theorem q04AnchorAt1536 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 1536 96 = true := by decide +kernel
theorem q04AnchorAt1632 : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 1632 22 = true := by decide +kernel

theorem q04Anchor : Lite.pack (q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4)) 0 1654 = true :=
  (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=0) (b:=1536) (n:=1536) (m:=118) rfl (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q04AnchorAt0 q04AnchorAt96) (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q04AnchorAt192 q04AnchorAt288)) (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q04AnchorAt384 q04AnchorAt480) (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q04AnchorAt576 q04AnchorAt672))) (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q04AnchorAt768 q04AnchorAt864) (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q04AnchorAt960 q04AnchorAt1056)) (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q04AnchorAt1152 q04AnchorAt1248) (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl q04AnchorAt1344 q04AnchorAt1440)))) (Ladder.pair (f:=(q04.anchor (Slim.ledger.coarse 4) (Slim.ledger.top 4))) (a:=1536) (b:=1632) (n:=96) (m:=22) rfl q04AnchorAt1536 q04AnchorAt1632))

#print axioms q04Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
