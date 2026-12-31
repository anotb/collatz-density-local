module
public import D37DeltaQuadTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem line12288At12288 : Lite.pack (test table) 12288 96 = true := by decide +kernel
theorem line12288At12384 : Lite.pack (test table) 12384 96 = true := by decide +kernel
theorem line12288At12480 : Lite.pack (test table) 12480 96 = true := by decide +kernel
theorem line12288At12576 : Lite.pack (test table) 12576 96 = true := by decide +kernel
theorem line12288At12672 : Lite.pack (test table) 12672 96 = true := by decide +kernel
theorem line12288At12768 : Lite.pack (test table) 12768 96 = true := by decide +kernel
theorem line12288At12864 : Lite.pack (test table) 12864 96 = true := by decide +kernel
theorem line12288At12960 : Lite.pack (test table) 12960 96 = true := by decide +kernel
theorem line12288At13056 : Lite.pack (test table) 13056 96 = true := by decide +kernel
theorem line12288At13152 : Lite.pack (test table) 13152 96 = true := by decide +kernel
theorem line12288At13248 : Lite.pack (test table) 13248 96 = true := by decide +kernel
theorem line12288At13344 : Lite.pack (test table) 13344 96 = true := by decide +kernel
theorem line12288At13440 : Lite.pack (test table) 13440 96 = true := by decide +kernel
theorem line12288At13536 : Lite.pack (test table) 13536 96 = true := by decide +kernel
theorem line12288At13632 : Lite.pack (test table) 13632 96 = true := by decide +kernel
theorem line12288At13728 : Lite.pack (test table) 13728 96 = true := by decide +kernel
theorem line12288At13824 : Lite.pack (test table) 13824 96 = true := by decide +kernel
theorem line12288At13920 : Lite.pack (test table) 13920 96 = true := by decide +kernel
theorem line12288At14016 : Lite.pack (test table) 14016 96 = true := by decide +kernel
theorem line12288At14112 : Lite.pack (test table) 14112 96 = true := by decide +kernel
theorem line12288At14208 : Lite.pack (test table) 14208 96 = true := by decide +kernel
theorem line12288At14304 : Lite.pack (test table) 14304 96 = true := by decide +kernel
theorem line12288At14400 : Lite.pack (test table) 14400 96 = true := by decide +kernel
theorem line12288At14496 : Lite.pack (test table) 14496 96 = true := by decide +kernel
theorem line12288At14592 : Lite.pack (test table) 14592 96 = true := by decide +kernel
theorem line12288At14688 : Lite.pack (test table) 14688 96 = true := by decide +kernel
theorem line12288At14784 : Lite.pack (test table) 14784 96 = true := by decide +kernel
theorem line12288At14880 : Lite.pack (test table) 14880 96 = true := by decide +kernel
theorem line12288At14976 : Lite.pack (test table) 14976 96 = true := by decide +kernel
theorem line12288At15072 : Lite.pack (test table) 15072 96 = true := by decide +kernel
theorem line12288At15168 : Lite.pack (test table) 15168 96 = true := by decide +kernel
theorem line12288At15264 : Lite.pack (test table) 15264 96 = true := by decide +kernel

theorem line12288 : Lite.pack (test table) 12288 3072 = true :=
  (Ladder.pair (f:=(test table)) (a:=12288) (b:=13824) (n:=1536) (m:=1536) rfl (Ladder.pair (f:=(test table)) (a:=12288) (b:=13056) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=12288) (b:=12672) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=12288) (b:=12480) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=12288) (b:=12384) (n:=96) (m:=96) rfl line12288At12288 line12288At12384) (Ladder.pair (f:=(test table)) (a:=12480) (b:=12576) (n:=96) (m:=96) rfl line12288At12480 line12288At12576)) (Ladder.pair (f:=(test table)) (a:=12672) (b:=12864) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=12672) (b:=12768) (n:=96) (m:=96) rfl line12288At12672 line12288At12768) (Ladder.pair (f:=(test table)) (a:=12864) (b:=12960) (n:=96) (m:=96) rfl line12288At12864 line12288At12960))) (Ladder.pair (f:=(test table)) (a:=13056) (b:=13440) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=13056) (b:=13248) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=13056) (b:=13152) (n:=96) (m:=96) rfl line12288At13056 line12288At13152) (Ladder.pair (f:=(test table)) (a:=13248) (b:=13344) (n:=96) (m:=96) rfl line12288At13248 line12288At13344)) (Ladder.pair (f:=(test table)) (a:=13440) (b:=13632) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=13440) (b:=13536) (n:=96) (m:=96) rfl line12288At13440 line12288At13536) (Ladder.pair (f:=(test table)) (a:=13632) (b:=13728) (n:=96) (m:=96) rfl line12288At13632 line12288At13728)))) (Ladder.pair (f:=(test table)) (a:=13824) (b:=14592) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=13824) (b:=14208) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=13824) (b:=14016) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=13824) (b:=13920) (n:=96) (m:=96) rfl line12288At13824 line12288At13920) (Ladder.pair (f:=(test table)) (a:=14016) (b:=14112) (n:=96) (m:=96) rfl line12288At14016 line12288At14112)) (Ladder.pair (f:=(test table)) (a:=14208) (b:=14400) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=14208) (b:=14304) (n:=96) (m:=96) rfl line12288At14208 line12288At14304) (Ladder.pair (f:=(test table)) (a:=14400) (b:=14496) (n:=96) (m:=96) rfl line12288At14400 line12288At14496))) (Ladder.pair (f:=(test table)) (a:=14592) (b:=14976) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=14592) (b:=14784) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=14592) (b:=14688) (n:=96) (m:=96) rfl line12288At14592 line12288At14688) (Ladder.pair (f:=(test table)) (a:=14784) (b:=14880) (n:=96) (m:=96) rfl line12288At14784 line12288At14880)) (Ladder.pair (f:=(test table)) (a:=14976) (b:=15168) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=14976) (b:=15072) (n:=96) (m:=96) rfl line12288At14976 line12288At15072) (Ladder.pair (f:=(test table)) (a:=15168) (b:=15264) (n:=96) (m:=96) rfl line12288At15168 line12288At15264)))))

#print axioms line12288

end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
