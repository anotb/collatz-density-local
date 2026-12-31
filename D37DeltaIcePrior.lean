module
public import D37DeltaIceCells

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.IceBook
open IceFlower Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem startingAt0 : Lite.pack base 0 128 = true := by decide +kernel
theorem startingAt128 : Lite.pack base 128 128 = true := by decide +kernel
theorem startingAt256 : Lite.pack base 256 128 = true := by decide +kernel
theorem startingAt384 : Lite.pack base 384 128 = true := by decide +kernel
theorem startingAt512 : Lite.pack base 512 128 = true := by decide +kernel
theorem startingAt640 : Lite.pack base 640 128 = true := by decide +kernel
theorem startingAt768 : Lite.pack base 768 128 = true := by decide +kernel
theorem startingAt896 : Lite.pack base 896 128 = true := by decide +kernel
theorem startingAt1024 : Lite.pack base 1024 128 = true := by decide +kernel
theorem startingAt1152 : Lite.pack base 1152 128 = true := by decide +kernel
theorem startingAt1280 : Lite.pack base 1280 128 = true := by decide +kernel
theorem startingAt1408 : Lite.pack base 1408 128 = true := by decide +kernel
theorem startingAt1536 : Lite.pack base 1536 128 = true := by decide +kernel
theorem startingAt1664 : Lite.pack base 1664 128 = true := by decide +kernel
theorem startingAt1792 : Lite.pack base 1792 128 = true := by decide +kernel
theorem startingAt1920 : Lite.pack base 1920 128 = true := by decide +kernel
theorem startingAt2048 : Lite.pack base 2048 128 = true := by decide +kernel
theorem startingAt2176 : Lite.pack base 2176 128 = true := by decide +kernel
theorem startingAt2304 : Lite.pack base 2304 128 = true := by decide +kernel
theorem startingAt2432 : Lite.pack base 2432 77 = true := by decide +kernel

theorem starting : Lite.pack base 0 2509 = true :=
  (Ladder.pair (f:=base) (a:=0) (b:=1280) (n:=1280) (m:=1229) rfl (Ladder.pair (f:=base) (a:=0) (b:=640) (n:=640) (m:=640) rfl (Ladder.pair (f:=base) (a:=0) (b:=256) (n:=256) (m:=384) rfl (Ladder.pair (f:=base) (a:=0) (b:=128) (n:=128) (m:=128) rfl startingAt0 startingAt128) (Ladder.pair (f:=base) (a:=256) (b:=384) (n:=128) (m:=256) rfl startingAt256 (Ladder.pair (f:=base) (a:=384) (b:=512) (n:=128) (m:=128) rfl startingAt384 startingAt512))) (Ladder.pair (f:=base) (a:=640) (b:=896) (n:=256) (m:=384) rfl (Ladder.pair (f:=base) (a:=640) (b:=768) (n:=128) (m:=128) rfl startingAt640 startingAt768) (Ladder.pair (f:=base) (a:=896) (b:=1024) (n:=128) (m:=256) rfl startingAt896 (Ladder.pair (f:=base) (a:=1024) (b:=1152) (n:=128) (m:=128) rfl startingAt1024 startingAt1152)))) (Ladder.pair (f:=base) (a:=1280) (b:=1920) (n:=640) (m:=589) rfl (Ladder.pair (f:=base) (a:=1280) (b:=1536) (n:=256) (m:=384) rfl (Ladder.pair (f:=base) (a:=1280) (b:=1408) (n:=128) (m:=128) rfl startingAt1280 startingAt1408) (Ladder.pair (f:=base) (a:=1536) (b:=1664) (n:=128) (m:=256) rfl startingAt1536 (Ladder.pair (f:=base) (a:=1664) (b:=1792) (n:=128) (m:=128) rfl startingAt1664 startingAt1792))) (Ladder.pair (f:=base) (a:=1920) (b:=2176) (n:=256) (m:=333) rfl (Ladder.pair (f:=base) (a:=1920) (b:=2048) (n:=128) (m:=128) rfl startingAt1920 startingAt2048) (Ladder.pair (f:=base) (a:=2176) (b:=2304) (n:=128) (m:=205) rfl startingAt2176 (Ladder.pair (f:=base) (a:=2304) (b:=2432) (n:=128) (m:=77) rfl startingAt2304 startingAt2432)))))

#print axioms starting
end CollatzLocal.Narrow.DensityRoute.Port.IceBook
end
