module
public import D37DeltaBloomSet07Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q07AnchorAt0 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 0 96 = true := by decide +kernel
theorem q07AnchorAt96 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 96 96 = true := by decide +kernel
theorem q07AnchorAt192 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 192 96 = true := by decide +kernel
theorem q07AnchorAt288 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 288 96 = true := by decide +kernel
theorem q07AnchorAt384 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 384 96 = true := by decide +kernel
theorem q07AnchorAt480 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 480 96 = true := by decide +kernel
theorem q07AnchorAt576 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 576 96 = true := by decide +kernel
theorem q07AnchorAt672 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 672 96 = true := by decide +kernel
theorem q07AnchorAt768 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 768 96 = true := by decide +kernel
theorem q07AnchorAt864 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 864 96 = true := by decide +kernel
theorem q07AnchorAt960 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 960 96 = true := by decide +kernel
theorem q07AnchorAt1056 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 1056 96 = true := by decide +kernel
theorem q07AnchorAt1152 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 1152 96 = true := by decide +kernel
theorem q07AnchorAt1248 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 1248 96 = true := by decide +kernel
theorem q07AnchorAt1344 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 1344 96 = true := by decide +kernel
theorem q07AnchorAt1440 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 1440 96 = true := by decide +kernel
theorem q07AnchorAt1536 : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 1536 58 = true := by decide +kernel

theorem q07Anchor : Lite.pack (q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7)) 0 1594 = true :=
  (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=0) (b:=1536) (n:=1536) (m:=58) rfl (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q07AnchorAt0 q07AnchorAt96) (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q07AnchorAt192 q07AnchorAt288)) (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q07AnchorAt384 q07AnchorAt480) (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q07AnchorAt576 q07AnchorAt672))) (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q07AnchorAt768 q07AnchorAt864) (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q07AnchorAt960 q07AnchorAt1056)) (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q07AnchorAt1152 q07AnchorAt1248) (Ladder.pair (f:=(q07.anchor (Slim.ledger.coarse 7) (Slim.ledger.top 7))) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl q07AnchorAt1344 q07AnchorAt1440)))) q07AnchorAt1536)

#print axioms q07Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
