module
public import D37DeltaBloomSet15Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q15AnchorAt0 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 0 96 = true := by decide +kernel
theorem q15AnchorAt96 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 96 96 = true := by decide +kernel
theorem q15AnchorAt192 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 192 96 = true := by decide +kernel
theorem q15AnchorAt288 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 288 96 = true := by decide +kernel
theorem q15AnchorAt384 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 384 96 = true := by decide +kernel
theorem q15AnchorAt480 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 480 96 = true := by decide +kernel
theorem q15AnchorAt576 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 576 96 = true := by decide +kernel
theorem q15AnchorAt672 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 672 96 = true := by decide +kernel
theorem q15AnchorAt768 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 768 96 = true := by decide +kernel
theorem q15AnchorAt864 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 864 96 = true := by decide +kernel
theorem q15AnchorAt960 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 960 96 = true := by decide +kernel
theorem q15AnchorAt1056 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 1056 96 = true := by decide +kernel
theorem q15AnchorAt1152 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 1152 96 = true := by decide +kernel
theorem q15AnchorAt1248 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 1248 96 = true := by decide +kernel
theorem q15AnchorAt1344 : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 1344 34 = true := by decide +kernel

theorem q15Anchor : Lite.pack (q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15)) 0 1378 = true :=
  (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=0) (b:=768) (n:=768) (m:=610) rfl (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q15AnchorAt0 q15AnchorAt96) (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q15AnchorAt192 q15AnchorAt288)) (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q15AnchorAt384 q15AnchorAt480) (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q15AnchorAt576 q15AnchorAt672))) (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=768) (b:=1152) (n:=384) (m:=226) rfl (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q15AnchorAt768 q15AnchorAt864) (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q15AnchorAt960 q15AnchorAt1056)) (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=1152) (b:=1344) (n:=192) (m:=34) rfl (Ladder.pair (f:=(q15.anchor (Slim.ledger.coarse 15) (Slim.ledger.top 15))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q15AnchorAt1152 q15AnchorAt1248) q15AnchorAt1344)))

#print axioms q15Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
