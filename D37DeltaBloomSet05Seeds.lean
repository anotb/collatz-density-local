module
public import D37DeltaBloomSet05Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q05AnchorAt0 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 0 96 = true := by decide +kernel
theorem q05AnchorAt96 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 96 96 = true := by decide +kernel
theorem q05AnchorAt192 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 192 96 = true := by decide +kernel
theorem q05AnchorAt288 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 288 96 = true := by decide +kernel
theorem q05AnchorAt384 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 384 96 = true := by decide +kernel
theorem q05AnchorAt480 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 480 96 = true := by decide +kernel
theorem q05AnchorAt576 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 576 96 = true := by decide +kernel
theorem q05AnchorAt672 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 672 96 = true := by decide +kernel
theorem q05AnchorAt768 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 768 96 = true := by decide +kernel
theorem q05AnchorAt864 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 864 96 = true := by decide +kernel
theorem q05AnchorAt960 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 960 96 = true := by decide +kernel
theorem q05AnchorAt1056 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 1056 96 = true := by decide +kernel
theorem q05AnchorAt1152 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 1152 96 = true := by decide +kernel
theorem q05AnchorAt1248 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 1248 96 = true := by decide +kernel
theorem q05AnchorAt1344 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 1344 96 = true := by decide +kernel
theorem q05AnchorAt1440 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 1440 96 = true := by decide +kernel
theorem q05AnchorAt1536 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 1536 96 = true := by decide +kernel
theorem q05AnchorAt1632 : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 1632 55 = true := by decide +kernel

theorem q05Anchor : Lite.pack (q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5)) 0 1687 = true :=
  (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=0) (b:=1536) (n:=1536) (m:=151) rfl (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q05AnchorAt0 q05AnchorAt96) (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q05AnchorAt192 q05AnchorAt288)) (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q05AnchorAt384 q05AnchorAt480) (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q05AnchorAt576 q05AnchorAt672))) (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q05AnchorAt768 q05AnchorAt864) (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q05AnchorAt960 q05AnchorAt1056)) (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q05AnchorAt1152 q05AnchorAt1248) (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl q05AnchorAt1344 q05AnchorAt1440)))) (Ladder.pair (f:=(q05.anchor (Slim.ledger.coarse 5) (Slim.ledger.top 5))) (a:=1536) (b:=1632) (n:=96) (m:=55) rfl q05AnchorAt1536 q05AnchorAt1632))

#print axioms q05Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
