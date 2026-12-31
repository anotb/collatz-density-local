module
public import D37DeltaBloomSet01Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q01AnchorAt0 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 0 96 = true := by decide +kernel
theorem q01AnchorAt96 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 96 96 = true := by decide +kernel
theorem q01AnchorAt192 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 192 96 = true := by decide +kernel
theorem q01AnchorAt288 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 288 96 = true := by decide +kernel
theorem q01AnchorAt384 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 384 96 = true := by decide +kernel
theorem q01AnchorAt480 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 480 96 = true := by decide +kernel
theorem q01AnchorAt576 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 576 96 = true := by decide +kernel
theorem q01AnchorAt672 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 672 96 = true := by decide +kernel
theorem q01AnchorAt768 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 768 96 = true := by decide +kernel
theorem q01AnchorAt864 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 864 96 = true := by decide +kernel
theorem q01AnchorAt960 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 960 96 = true := by decide +kernel
theorem q01AnchorAt1056 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 1056 96 = true := by decide +kernel
theorem q01AnchorAt1152 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 1152 96 = true := by decide +kernel
theorem q01AnchorAt1248 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 1248 96 = true := by decide +kernel
theorem q01AnchorAt1344 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 1344 96 = true := by decide +kernel
theorem q01AnchorAt1440 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 1440 96 = true := by decide +kernel
theorem q01AnchorAt1536 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 1536 96 = true := by decide +kernel
theorem q01AnchorAt1632 : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 1632 25 = true := by decide +kernel

theorem q01Anchor : Lite.pack (q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1)) 0 1657 = true :=
  (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=0) (b:=1536) (n:=1536) (m:=121) rfl (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q01AnchorAt0 q01AnchorAt96) (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q01AnchorAt192 q01AnchorAt288)) (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q01AnchorAt384 q01AnchorAt480) (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q01AnchorAt576 q01AnchorAt672))) (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q01AnchorAt768 q01AnchorAt864) (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q01AnchorAt960 q01AnchorAt1056)) (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q01AnchorAt1152 q01AnchorAt1248) (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl q01AnchorAt1344 q01AnchorAt1440)))) (Ladder.pair (f:=(q01.anchor (Slim.ledger.coarse 1) (Slim.ledger.top 1))) (a:=1536) (b:=1632) (n:=96) (m:=25) rfl q01AnchorAt1536 q01AnchorAt1632))

#print axioms q01Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
