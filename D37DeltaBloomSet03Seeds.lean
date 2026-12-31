module
public import D37DeltaBloomSet03Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q03AnchorAt0 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 0 96 = true := by decide +kernel
theorem q03AnchorAt96 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 96 96 = true := by decide +kernel
theorem q03AnchorAt192 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 192 96 = true := by decide +kernel
theorem q03AnchorAt288 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 288 96 = true := by decide +kernel
theorem q03AnchorAt384 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 384 96 = true := by decide +kernel
theorem q03AnchorAt480 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 480 96 = true := by decide +kernel
theorem q03AnchorAt576 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 576 96 = true := by decide +kernel
theorem q03AnchorAt672 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 672 96 = true := by decide +kernel
theorem q03AnchorAt768 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 768 96 = true := by decide +kernel
theorem q03AnchorAt864 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 864 96 = true := by decide +kernel
theorem q03AnchorAt960 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 960 96 = true := by decide +kernel
theorem q03AnchorAt1056 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 1056 96 = true := by decide +kernel
theorem q03AnchorAt1152 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 1152 96 = true := by decide +kernel
theorem q03AnchorAt1248 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 1248 96 = true := by decide +kernel
theorem q03AnchorAt1344 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 1344 96 = true := by decide +kernel
theorem q03AnchorAt1440 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 1440 96 = true := by decide +kernel
theorem q03AnchorAt1536 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 1536 96 = true := by decide +kernel
theorem q03AnchorAt1632 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 1632 96 = true := by decide +kernel
theorem q03AnchorAt1728 : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 1728 5 = true := by decide +kernel

theorem q03Anchor : Lite.pack (q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3)) 0 1733 = true :=
  (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=0) (b:=1536) (n:=1536) (m:=197) rfl (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q03AnchorAt0 q03AnchorAt96) (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q03AnchorAt192 q03AnchorAt288)) (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q03AnchorAt384 q03AnchorAt480) (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q03AnchorAt576 q03AnchorAt672))) (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q03AnchorAt768 q03AnchorAt864) (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q03AnchorAt960 q03AnchorAt1056)) (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q03AnchorAt1152 q03AnchorAt1248) (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl q03AnchorAt1344 q03AnchorAt1440)))) (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=1536) (b:=1728) (n:=192) (m:=5) rfl (Ladder.pair (f:=(q03.anchor (Slim.ledger.coarse 3) (Slim.ledger.top 3))) (a:=1536) (b:=1632) (n:=96) (m:=96) rfl q03AnchorAt1536 q03AnchorAt1632) q03AnchorAt1728))

#print axioms q03Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
