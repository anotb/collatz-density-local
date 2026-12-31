module
public import D37DeltaBloomSet16Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q16AnchorAt0 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 0 96 = true := by decide +kernel
theorem q16AnchorAt96 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 96 96 = true := by decide +kernel
theorem q16AnchorAt192 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 192 96 = true := by decide +kernel
theorem q16AnchorAt288 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 288 96 = true := by decide +kernel
theorem q16AnchorAt384 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 384 96 = true := by decide +kernel
theorem q16AnchorAt480 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 480 96 = true := by decide +kernel
theorem q16AnchorAt576 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 576 96 = true := by decide +kernel
theorem q16AnchorAt672 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 672 96 = true := by decide +kernel
theorem q16AnchorAt768 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 768 96 = true := by decide +kernel
theorem q16AnchorAt864 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 864 96 = true := by decide +kernel
theorem q16AnchorAt960 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 960 96 = true := by decide +kernel
theorem q16AnchorAt1056 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 1056 96 = true := by decide +kernel
theorem q16AnchorAt1152 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 1152 96 = true := by decide +kernel
theorem q16AnchorAt1248 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 1248 96 = true := by decide +kernel
theorem q16AnchorAt1344 : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 1344 10 = true := by decide +kernel

theorem q16Anchor : Lite.pack (q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16)) 0 1354 = true :=
  (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=0) (b:=768) (n:=768) (m:=586) rfl (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q16AnchorAt0 q16AnchorAt96) (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q16AnchorAt192 q16AnchorAt288)) (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q16AnchorAt384 q16AnchorAt480) (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q16AnchorAt576 q16AnchorAt672))) (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=768) (b:=1152) (n:=384) (m:=202) rfl (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q16AnchorAt768 q16AnchorAt864) (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q16AnchorAt960 q16AnchorAt1056)) (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=1152) (b:=1344) (n:=192) (m:=10) rfl (Ladder.pair (f:=(q16.anchor (Slim.ledger.coarse 16) (Slim.ledger.top 16))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q16AnchorAt1152 q16AnchorAt1248) q16AnchorAt1344)))

#print axioms q16Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
