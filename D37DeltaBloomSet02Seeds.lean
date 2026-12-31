module
public import D37DeltaBloomSet02Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q02AnchorAt0 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 0 96 = true := by decide +kernel
theorem q02AnchorAt96 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 96 96 = true := by decide +kernel
theorem q02AnchorAt192 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 192 96 = true := by decide +kernel
theorem q02AnchorAt288 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 288 96 = true := by decide +kernel
theorem q02AnchorAt384 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 384 96 = true := by decide +kernel
theorem q02AnchorAt480 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 480 96 = true := by decide +kernel
theorem q02AnchorAt576 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 576 96 = true := by decide +kernel
theorem q02AnchorAt672 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 672 96 = true := by decide +kernel
theorem q02AnchorAt768 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 768 96 = true := by decide +kernel
theorem q02AnchorAt864 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 864 96 = true := by decide +kernel
theorem q02AnchorAt960 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 960 96 = true := by decide +kernel
theorem q02AnchorAt1056 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 1056 96 = true := by decide +kernel
theorem q02AnchorAt1152 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 1152 96 = true := by decide +kernel
theorem q02AnchorAt1248 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 1248 96 = true := by decide +kernel
theorem q02AnchorAt1344 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 1344 96 = true := by decide +kernel
theorem q02AnchorAt1440 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 1440 96 = true := by decide +kernel
theorem q02AnchorAt1536 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 1536 96 = true := by decide +kernel
theorem q02AnchorAt1632 : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 1632 25 = true := by decide +kernel

theorem q02Anchor : Lite.pack (q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2)) 0 1657 = true :=
  (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=0) (b:=1536) (n:=1536) (m:=121) rfl (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q02AnchorAt0 q02AnchorAt96) (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q02AnchorAt192 q02AnchorAt288)) (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q02AnchorAt384 q02AnchorAt480) (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q02AnchorAt576 q02AnchorAt672))) (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q02AnchorAt768 q02AnchorAt864) (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q02AnchorAt960 q02AnchorAt1056)) (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q02AnchorAt1152 q02AnchorAt1248) (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl q02AnchorAt1344 q02AnchorAt1440)))) (Ladder.pair (f:=(q02.anchor (Slim.ledger.coarse 2) (Slim.ledger.top 2))) (a:=1536) (b:=1632) (n:=96) (m:=25) rfl q02AnchorAt1536 q02AnchorAt1632))

#print axioms q02Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
