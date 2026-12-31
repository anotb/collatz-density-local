module
public import D37DeltaBloomSet06Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q06AnchorAt0 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 0 96 = true := by decide +kernel
theorem q06AnchorAt96 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 96 96 = true := by decide +kernel
theorem q06AnchorAt192 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 192 96 = true := by decide +kernel
theorem q06AnchorAt288 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 288 96 = true := by decide +kernel
theorem q06AnchorAt384 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 384 96 = true := by decide +kernel
theorem q06AnchorAt480 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 480 96 = true := by decide +kernel
theorem q06AnchorAt576 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 576 96 = true := by decide +kernel
theorem q06AnchorAt672 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 672 96 = true := by decide +kernel
theorem q06AnchorAt768 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 768 96 = true := by decide +kernel
theorem q06AnchorAt864 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 864 96 = true := by decide +kernel
theorem q06AnchorAt960 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 960 96 = true := by decide +kernel
theorem q06AnchorAt1056 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 1056 96 = true := by decide +kernel
theorem q06AnchorAt1152 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 1152 96 = true := by decide +kernel
theorem q06AnchorAt1248 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 1248 96 = true := by decide +kernel
theorem q06AnchorAt1344 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 1344 96 = true := by decide +kernel
theorem q06AnchorAt1440 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 1440 96 = true := by decide +kernel
theorem q06AnchorAt1536 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 1536 96 = true := by decide +kernel
theorem q06AnchorAt1632 : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 1632 42 = true := by decide +kernel

theorem q06Anchor : Lite.pack (q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6)) 0 1674 = true :=
  (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=0) (b:=1536) (n:=1536) (m:=138) rfl (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q06AnchorAt0 q06AnchorAt96) (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q06AnchorAt192 q06AnchorAt288)) (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q06AnchorAt384 q06AnchorAt480) (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q06AnchorAt576 q06AnchorAt672))) (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q06AnchorAt768 q06AnchorAt864) (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q06AnchorAt960 q06AnchorAt1056)) (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q06AnchorAt1152 q06AnchorAt1248) (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl q06AnchorAt1344 q06AnchorAt1440)))) (Ladder.pair (f:=(q06.anchor (Slim.ledger.coarse 6) (Slim.ledger.top 6))) (a:=1536) (b:=1632) (n:=96) (m:=42) rfl q06AnchorAt1536 q06AnchorAt1632))

#print axioms q06Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
