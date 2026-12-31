module
public import D37DeltaBloomSet10Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q10AnchorAt0 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 0 96 = true := by decide +kernel
theorem q10AnchorAt96 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 96 96 = true := by decide +kernel
theorem q10AnchorAt192 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 192 96 = true := by decide +kernel
theorem q10AnchorAt288 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 288 96 = true := by decide +kernel
theorem q10AnchorAt384 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 384 96 = true := by decide +kernel
theorem q10AnchorAt480 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 480 96 = true := by decide +kernel
theorem q10AnchorAt576 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 576 96 = true := by decide +kernel
theorem q10AnchorAt672 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 672 96 = true := by decide +kernel
theorem q10AnchorAt768 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 768 96 = true := by decide +kernel
theorem q10AnchorAt864 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 864 96 = true := by decide +kernel
theorem q10AnchorAt960 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 960 96 = true := by decide +kernel
theorem q10AnchorAt1056 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 1056 96 = true := by decide +kernel
theorem q10AnchorAt1152 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 1152 96 = true := by decide +kernel
theorem q10AnchorAt1248 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 1248 96 = true := by decide +kernel
theorem q10AnchorAt1344 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 1344 96 = true := by decide +kernel
theorem q10AnchorAt1440 : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 1440 83 = true := by decide +kernel

theorem q10Anchor : Lite.pack (q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10)) 0 1523 = true :=
  (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=0) (b:=768) (n:=768) (m:=755) rfl (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q10AnchorAt0 q10AnchorAt96) (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q10AnchorAt192 q10AnchorAt288)) (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q10AnchorAt384 q10AnchorAt480) (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q10AnchorAt576 q10AnchorAt672))) (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=768) (b:=1152) (n:=384) (m:=371) rfl (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q10AnchorAt768 q10AnchorAt864) (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q10AnchorAt960 q10AnchorAt1056)) (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=1152) (b:=1344) (n:=192) (m:=179) rfl (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q10AnchorAt1152 q10AnchorAt1248) (Ladder.pair (f:=(q10.anchor (Slim.ledger.coarse 10) (Slim.ledger.top 10))) (a:=1344) (b:=1440) (n:=96) (m:=83) rfl q10AnchorAt1344 q10AnchorAt1440))))

#print axioms q10Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
