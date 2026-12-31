module
public import D37DeltaQuadTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem line0At0 : Lite.pack (test table) 0 96 = true := by decide +kernel
theorem line0At96 : Lite.pack (test table) 96 96 = true := by decide +kernel
theorem line0At192 : Lite.pack (test table) 192 96 = true := by decide +kernel
theorem line0At288 : Lite.pack (test table) 288 96 = true := by decide +kernel
theorem line0At384 : Lite.pack (test table) 384 96 = true := by decide +kernel
theorem line0At480 : Lite.pack (test table) 480 96 = true := by decide +kernel
theorem line0At576 : Lite.pack (test table) 576 96 = true := by decide +kernel
theorem line0At672 : Lite.pack (test table) 672 96 = true := by decide +kernel
theorem line0At768 : Lite.pack (test table) 768 96 = true := by decide +kernel
theorem line0At864 : Lite.pack (test table) 864 96 = true := by decide +kernel
theorem line0At960 : Lite.pack (test table) 960 96 = true := by decide +kernel
theorem line0At1056 : Lite.pack (test table) 1056 96 = true := by decide +kernel
theorem line0At1152 : Lite.pack (test table) 1152 96 = true := by decide +kernel
theorem line0At1248 : Lite.pack (test table) 1248 96 = true := by decide +kernel
theorem line0At1344 : Lite.pack (test table) 1344 96 = true := by decide +kernel
theorem line0At1440 : Lite.pack (test table) 1440 96 = true := by decide +kernel
theorem line0At1536 : Lite.pack (test table) 1536 96 = true := by decide +kernel
theorem line0At1632 : Lite.pack (test table) 1632 96 = true := by decide +kernel
theorem line0At1728 : Lite.pack (test table) 1728 96 = true := by decide +kernel
theorem line0At1824 : Lite.pack (test table) 1824 96 = true := by decide +kernel
theorem line0At1920 : Lite.pack (test table) 1920 96 = true := by decide +kernel
theorem line0At2016 : Lite.pack (test table) 2016 96 = true := by decide +kernel
theorem line0At2112 : Lite.pack (test table) 2112 96 = true := by decide +kernel
theorem line0At2208 : Lite.pack (test table) 2208 96 = true := by decide +kernel
theorem line0At2304 : Lite.pack (test table) 2304 96 = true := by decide +kernel
theorem line0At2400 : Lite.pack (test table) 2400 96 = true := by decide +kernel
theorem line0At2496 : Lite.pack (test table) 2496 96 = true := by decide +kernel
theorem line0At2592 : Lite.pack (test table) 2592 96 = true := by decide +kernel
theorem line0At2688 : Lite.pack (test table) 2688 96 = true := by decide +kernel
theorem line0At2784 : Lite.pack (test table) 2784 96 = true := by decide +kernel
theorem line0At2880 : Lite.pack (test table) 2880 96 = true := by decide +kernel
theorem line0At2976 : Lite.pack (test table) 2976 96 = true := by decide +kernel

theorem line0 : Lite.pack (test table) 0 3072 = true :=
  (Ladder.pair (f:=(test table)) (a:=0) (b:=1536) (n:=1536) (m:=1536) rfl (Ladder.pair (f:=(test table)) (a:=0) (b:=768) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=0) (b:=384) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=0) (b:=192) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=0) (b:=96) (n:=96) (m:=96) rfl line0At0 line0At96) (Ladder.pair (f:=(test table)) (a:=192) (b:=288) (n:=96) (m:=96) rfl line0At192 line0At288)) (Ladder.pair (f:=(test table)) (a:=384) (b:=576) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=384) (b:=480) (n:=96) (m:=96) rfl line0At384 line0At480) (Ladder.pair (f:=(test table)) (a:=576) (b:=672) (n:=96) (m:=96) rfl line0At576 line0At672))) (Ladder.pair (f:=(test table)) (a:=768) (b:=1152) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=768) (b:=960) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=768) (b:=864) (n:=96) (m:=96) rfl line0At768 line0At864) (Ladder.pair (f:=(test table)) (a:=960) (b:=1056) (n:=96) (m:=96) rfl line0At960 line0At1056)) (Ladder.pair (f:=(test table)) (a:=1152) (b:=1344) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=1152) (b:=1248) (n:=96) (m:=96) rfl line0At1152 line0At1248) (Ladder.pair (f:=(test table)) (a:=1344) (b:=1440) (n:=96) (m:=96) rfl line0At1344 line0At1440)))) (Ladder.pair (f:=(test table)) (a:=1536) (b:=2304) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=1536) (b:=1920) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=1536) (b:=1728) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=1536) (b:=1632) (n:=96) (m:=96) rfl line0At1536 line0At1632) (Ladder.pair (f:=(test table)) (a:=1728) (b:=1824) (n:=96) (m:=96) rfl line0At1728 line0At1824)) (Ladder.pair (f:=(test table)) (a:=1920) (b:=2112) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=1920) (b:=2016) (n:=96) (m:=96) rfl line0At1920 line0At2016) (Ladder.pair (f:=(test table)) (a:=2112) (b:=2208) (n:=96) (m:=96) rfl line0At2112 line0At2208))) (Ladder.pair (f:=(test table)) (a:=2304) (b:=2688) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=2304) (b:=2496) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=2304) (b:=2400) (n:=96) (m:=96) rfl line0At2304 line0At2400) (Ladder.pair (f:=(test table)) (a:=2496) (b:=2592) (n:=96) (m:=96) rfl line0At2496 line0At2592)) (Ladder.pair (f:=(test table)) (a:=2688) (b:=2880) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=2688) (b:=2784) (n:=96) (m:=96) rfl line0At2688 line0At2784) (Ladder.pair (f:=(test table)) (a:=2880) (b:=2976) (n:=96) (m:=96) rfl line0At2880 line0At2976)))))

#print axioms line0

end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
