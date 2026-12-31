module
public import D37DeltaBloomSet13Table
public import D37PaceData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q13AnchorAt0 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 0 96 = true := by decide +kernel
theorem q13AnchorAt96 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 96 96 = true := by decide +kernel
theorem q13AnchorAt192 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 192 96 = true := by decide +kernel
theorem q13AnchorAt288 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 288 96 = true := by decide +kernel
theorem q13AnchorAt384 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 384 96 = true := by decide +kernel
theorem q13AnchorAt480 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 480 96 = true := by decide +kernel
theorem q13AnchorAt576 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 576 96 = true := by decide +kernel
theorem q13AnchorAt672 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 672 96 = true := by decide +kernel
theorem q13AnchorAt768 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 768 96 = true := by decide +kernel
theorem q13AnchorAt864 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 864 96 = true := by decide +kernel
theorem q13AnchorAt960 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 960 96 = true := by decide +kernel
theorem q13AnchorAt1056 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 1056 96 = true := by decide +kernel
theorem q13AnchorAt1152 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 1152 96 = true := by decide +kernel
theorem q13AnchorAt1248 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 1248 96 = true := by decide +kernel
theorem q13AnchorAt1344 : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 1344 73 = true := by decide +kernel

theorem q13Anchor : Lite.pack (q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13)) 0 1417 = true :=
  (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=0) (b:=768) (n:=768) (m:=649) rfl (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=0) (b:=96) (n:=96) (m:=96) rfl q13AnchorAt0 q13AnchorAt96) (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=192) (b:=288) (n:=96) (m:=96) rfl q13AnchorAt192 q13AnchorAt288)) (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=384) (b:=480) (n:=96) (m:=96) rfl q13AnchorAt384 q13AnchorAt480) (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=576) (b:=672) (n:=96) (m:=96) rfl q13AnchorAt576 q13AnchorAt672))) (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=768) (b:=1152) (n:=384) (m:=265) rfl (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=768) (b:=864) (n:=96) (m:=96) rfl q13AnchorAt768 q13AnchorAt864) (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=960) (b:=1056) (n:=96) (m:=96) rfl q13AnchorAt960 q13AnchorAt1056)) (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=1152) (b:=1344) (n:=192) (m:=73) rfl (Ladder.pair (f:=(q13.anchor (Slim.ledger.coarse 13) (Slim.ledger.top 13))) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl q13AnchorAt1152 q13AnchorAt1248) q13AnchorAt1344)))

#print axioms q13Anchor

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
