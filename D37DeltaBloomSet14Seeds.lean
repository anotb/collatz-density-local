module
public import D37DeltaBloomSet14Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q14AnchorAt0 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 0 96 = true := by decide +kernel
theorem q14AnchorAt96 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 96 96 = true := by decide +kernel
theorem q14AnchorAt192 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 192 96 = true := by decide +kernel
theorem q14AnchorAt288 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 288 96 = true := by decide +kernel
theorem q14AnchorAt384 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 384 96 = true := by decide +kernel
theorem q14AnchorAt480 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 480 96 = true := by decide +kernel
theorem q14AnchorAt576 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 576 96 = true := by decide +kernel
theorem q14AnchorAt672 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 672 96 = true := by decide +kernel
theorem q14AnchorAt768 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 768 96 = true := by decide +kernel
theorem q14AnchorAt864 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 864 96 = true := by decide +kernel
theorem q14AnchorAt960 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 960 96 = true := by decide +kernel
theorem q14AnchorAt1056 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 1056 96 = true := by decide +kernel
theorem q14AnchorAt1152 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 1152 96 = true := by decide +kernel
theorem q14AnchorAt1248 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 1248 96 = true := by decide +kernel
theorem q14AnchorAt1344 : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 1344 52 = true := by decide +kernel

theorem q14Anchor : Lite.pack (q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14)) 0 1396 = true :=
  (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=0) (b:=768) (n:=768) (m:=628) rfl (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q14AnchorAt0 q14AnchorAt96) (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q14AnchorAt192 q14AnchorAt288)) (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q14AnchorAt384 q14AnchorAt480) (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q14AnchorAt576 q14AnchorAt672))) (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=768) (b:=1152) (n:=384) (m:=244) rfl (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q14AnchorAt768 q14AnchorAt864) (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q14AnchorAt960 q14AnchorAt1056)) (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=1152) (b:=1344) (n:=192) (m:=52) rfl (Ladder.pair (f:=(q14.anchor (Slim.ledger.coarse 14) (Slim.ledger.top 14))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q14AnchorAt1152 q14AnchorAt1248) q14AnchorAt1344)))

#print axioms q14Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
