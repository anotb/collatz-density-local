module
public import D37DeltaBloomSet00Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q00AnchorAt0 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 0 96 = true := by decide +kernel
theorem q00AnchorAt96 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 96 96 = true := by decide +kernel
theorem q00AnchorAt192 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 192 96 = true := by decide +kernel
theorem q00AnchorAt288 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 288 96 = true := by decide +kernel
theorem q00AnchorAt384 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 384 96 = true := by decide +kernel
theorem q00AnchorAt480 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 480 96 = true := by decide +kernel
theorem q00AnchorAt576 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 576 96 = true := by decide +kernel
theorem q00AnchorAt672 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 672 96 = true := by decide +kernel
theorem q00AnchorAt768 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 768 96 = true := by decide +kernel
theorem q00AnchorAt864 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 864 96 = true := by decide +kernel
theorem q00AnchorAt960 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 960 96 = true := by decide +kernel
theorem q00AnchorAt1056 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 1056 96 = true := by decide +kernel
theorem q00AnchorAt1152 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 1152 96 = true := by decide +kernel
theorem q00AnchorAt1248 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 1248 96 = true := by decide +kernel
theorem q00AnchorAt1344 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 1344 96 = true := by decide +kernel
theorem q00AnchorAt1440 : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 1440 38 = true := by decide +kernel

theorem q00Anchor : Lite.pack (q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0)) 0 1478 = true :=
  (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=0) (b:=768) (n:=768) (m:=710) rfl (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q00AnchorAt0 q00AnchorAt96) (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q00AnchorAt192 q00AnchorAt288)) (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q00AnchorAt384 q00AnchorAt480) (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q00AnchorAt576 q00AnchorAt672))) (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=768) (b:=1152) (n:=384) (m:=326) rfl (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q00AnchorAt768 q00AnchorAt864) (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q00AnchorAt960 q00AnchorAt1056)) (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=1152) (b:=1344) (n:=192) (m:=134) rfl (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q00AnchorAt1152 q00AnchorAt1248) (Ladder.pair (f:=(q00.anchor (Slim.ledger.coarse 0) (Slim.ledger.top 0))) (a:=1344) (b:=1440) (n:=96) (m:=38) rfl q00AnchorAt1344 q00AnchorAt1440))))

#print axioms q00Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
