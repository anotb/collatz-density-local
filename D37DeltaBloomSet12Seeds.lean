module
public import D37DeltaBloomSet12Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q12AnchorAt0 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 0 96 = true := by decide +kernel
theorem q12AnchorAt96 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 96 96 = true := by decide +kernel
theorem q12AnchorAt192 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 192 96 = true := by decide +kernel
theorem q12AnchorAt288 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 288 96 = true := by decide +kernel
theorem q12AnchorAt384 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 384 96 = true := by decide +kernel
theorem q12AnchorAt480 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 480 96 = true := by decide +kernel
theorem q12AnchorAt576 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 576 96 = true := by decide +kernel
theorem q12AnchorAt672 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 672 96 = true := by decide +kernel
theorem q12AnchorAt768 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 768 96 = true := by decide +kernel
theorem q12AnchorAt864 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 864 96 = true := by decide +kernel
theorem q12AnchorAt960 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 960 96 = true := by decide +kernel
theorem q12AnchorAt1056 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 1056 96 = true := by decide +kernel
theorem q12AnchorAt1152 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 1152 96 = true := by decide +kernel
theorem q12AnchorAt1248 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 1248 96 = true := by decide +kernel
theorem q12AnchorAt1344 : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 1344 89 = true := by decide +kernel

theorem q12Anchor : Lite.pack (q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12)) 0 1433 = true :=
  (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=0) (b:=768) (n:=768) (m:=665) rfl (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q12AnchorAt0 q12AnchorAt96) (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q12AnchorAt192 q12AnchorAt288)) (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q12AnchorAt384 q12AnchorAt480) (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q12AnchorAt576 q12AnchorAt672))) (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=768) (b:=1152) (n:=384) (m:=281) rfl (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q12AnchorAt768 q12AnchorAt864) (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q12AnchorAt960 q12AnchorAt1056)) (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=1152) (b:=1344) (n:=192) (m:=89) rfl (Ladder.pair (f:=(q12.anchor (Slim.ledger.coarse 12) (Slim.ledger.top 12))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q12AnchorAt1152 q12AnchorAt1248) q12AnchorAt1344)))

#print axioms q12Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
