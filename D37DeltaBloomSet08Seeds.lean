module
public import D37DeltaBloomSet08Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q08AnchorAt0 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 0 96 = true := by decide +kernel
theorem q08AnchorAt96 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 96 96 = true := by decide +kernel
theorem q08AnchorAt192 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 192 96 = true := by decide +kernel
theorem q08AnchorAt288 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 288 96 = true := by decide +kernel
theorem q08AnchorAt384 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 384 96 = true := by decide +kernel
theorem q08AnchorAt480 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 480 96 = true := by decide +kernel
theorem q08AnchorAt576 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 576 96 = true := by decide +kernel
theorem q08AnchorAt672 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 672 96 = true := by decide +kernel
theorem q08AnchorAt768 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 768 96 = true := by decide +kernel
theorem q08AnchorAt864 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 864 96 = true := by decide +kernel
theorem q08AnchorAt960 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 960 96 = true := by decide +kernel
theorem q08AnchorAt1056 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 1056 96 = true := by decide +kernel
theorem q08AnchorAt1152 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 1152 96 = true := by decide +kernel
theorem q08AnchorAt1248 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 1248 96 = true := by decide +kernel
theorem q08AnchorAt1344 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 1344 96 = true := by decide +kernel
theorem q08AnchorAt1440 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 1440 96 = true := by decide +kernel
theorem q08AnchorAt1536 : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 1536 76 = true := by decide +kernel

theorem q08Anchor : Lite.pack (q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8)) 0 1612 = true :=
  (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=0) (b:=1536) (n:=1536) (m:=76) rfl (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q08AnchorAt0 q08AnchorAt96) (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q08AnchorAt192 q08AnchorAt288)) (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q08AnchorAt384 q08AnchorAt480) (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q08AnchorAt576 q08AnchorAt672))) (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q08AnchorAt768 q08AnchorAt864) (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q08AnchorAt960 q08AnchorAt1056)) (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q08AnchorAt1152 q08AnchorAt1248) (Ladder.pair (f:=(q08.anchor (Slim.ledger.coarse 8) (Slim.ledger.top 8))) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl q08AnchorAt1344 q08AnchorAt1440)))) q08AnchorAt1536)

#print axioms q08Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
