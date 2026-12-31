module
public import D37DeltaBloomSet09Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q09AnchorAt0 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 0 96 = true := by decide +kernel
theorem q09AnchorAt96 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 96 96 = true := by decide +kernel
theorem q09AnchorAt192 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 192 96 = true := by decide +kernel
theorem q09AnchorAt288 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 288 96 = true := by decide +kernel
theorem q09AnchorAt384 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 384 96 = true := by decide +kernel
theorem q09AnchorAt480 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 480 96 = true := by decide +kernel
theorem q09AnchorAt576 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 576 96 = true := by decide +kernel
theorem q09AnchorAt672 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 672 96 = true := by decide +kernel
theorem q09AnchorAt768 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 768 96 = true := by decide +kernel
theorem q09AnchorAt864 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 864 96 = true := by decide +kernel
theorem q09AnchorAt960 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 960 96 = true := by decide +kernel
theorem q09AnchorAt1056 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 1056 96 = true := by decide +kernel
theorem q09AnchorAt1152 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 1152 96 = true := by decide +kernel
theorem q09AnchorAt1248 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 1248 96 = true := by decide +kernel
theorem q09AnchorAt1344 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 1344 96 = true := by decide +kernel
theorem q09AnchorAt1440 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 1440 96 = true := by decide +kernel
theorem q09AnchorAt1536 : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 1536 33 = true := by decide +kernel

theorem q09Anchor : Lite.pack (q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9)) 0 1569 = true :=
  (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=0) (b:=1536) (n:=1536) (m:=33) rfl (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q09AnchorAt0 q09AnchorAt96) (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q09AnchorAt192 q09AnchorAt288)) (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q09AnchorAt384 q09AnchorAt480) (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q09AnchorAt576 q09AnchorAt672))) (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q09AnchorAt768 q09AnchorAt864) (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q09AnchorAt960 q09AnchorAt1056)) (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q09AnchorAt1152 q09AnchorAt1248) (Ladder.pair (f:=(q09.anchor (Slim.ledger.coarse 9) (Slim.ledger.top 9))) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl q09AnchorAt1344 q09AnchorAt1440)))) q09AnchorAt1536)

#print axioms q09Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
