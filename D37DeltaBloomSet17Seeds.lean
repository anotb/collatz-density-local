module
public import D37DeltaBloomSet17Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q17AnchorAt0 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 0 96 = true := by decide +kernel
theorem q17AnchorAt96 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 96 96 = true := by decide +kernel
theorem q17AnchorAt192 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 192 96 = true := by decide +kernel
theorem q17AnchorAt288 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 288 96 = true := by decide +kernel
theorem q17AnchorAt384 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 384 96 = true := by decide +kernel
theorem q17AnchorAt480 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 480 96 = true := by decide +kernel
theorem q17AnchorAt576 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 576 96 = true := by decide +kernel
theorem q17AnchorAt672 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 672 96 = true := by decide +kernel
theorem q17AnchorAt768 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 768 96 = true := by decide +kernel
theorem q17AnchorAt864 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 864 96 = true := by decide +kernel
theorem q17AnchorAt960 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 960 96 = true := by decide +kernel
theorem q17AnchorAt1056 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 1056 96 = true := by decide +kernel
theorem q17AnchorAt1152 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 1152 96 = true := by decide +kernel
theorem q17AnchorAt1248 : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 1248 86 = true := by decide +kernel

theorem q17Anchor : Lite.pack (q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17)) 0 1334 = true :=
  (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=0) (b:=768) (n:=768) (m:=566) rfl (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q17AnchorAt0 q17AnchorAt96) (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q17AnchorAt192 q17AnchorAt288)) (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q17AnchorAt384 q17AnchorAt480) (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q17AnchorAt576 q17AnchorAt672))) (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=768) (b:=1152) (n:=384) (m:=182) rfl (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q17AnchorAt768 q17AnchorAt864) (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q17AnchorAt960 q17AnchorAt1056)) (Ladder.pair (f:=(q17.anchor (Slim.ledger.coarse 17) (Slim.ledger.top 17))) (a:=1152) (b:=1248) (n:=96) (m:=86) rfl q17AnchorAt1152 q17AnchorAt1248)))

#print axioms q17Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
