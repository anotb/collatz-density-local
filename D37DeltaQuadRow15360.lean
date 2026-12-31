module
public import D37DeltaQuadTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem line15360At15360 : Lite.pack (test table) 15360 96 = true := by decide +kernel
theorem line15360At15456 : Lite.pack (test table) 15456 96 = true := by decide +kernel
theorem line15360At15552 : Lite.pack (test table) 15552 96 = true := by decide +kernel
theorem line15360At15648 : Lite.pack (test table) 15648 96 = true := by decide +kernel
theorem line15360At15744 : Lite.pack (test table) 15744 96 = true := by decide +kernel
theorem line15360At15840 : Lite.pack (test table) 15840 96 = true := by decide +kernel
theorem line15360At15936 : Lite.pack (test table) 15936 96 = true := by decide +kernel
theorem line15360At16032 : Lite.pack (test table) 16032 96 = true := by decide +kernel
theorem line15360At16128 : Lite.pack (test table) 16128 96 = true := by decide +kernel
theorem line15360At16224 : Lite.pack (test table) 16224 96 = true := by decide +kernel
theorem line15360At16320 : Lite.pack (test table) 16320 96 = true := by decide +kernel
theorem line15360At16416 : Lite.pack (test table) 16416 96 = true := by decide +kernel
theorem line15360At16512 : Lite.pack (test table) 16512 96 = true := by decide +kernel
theorem line15360At16608 : Lite.pack (test table) 16608 96 = true := by decide +kernel
theorem line15360At16704 : Lite.pack (test table) 16704 96 = true := by decide +kernel
theorem line15360At16800 : Lite.pack (test table) 16800 96 = true := by decide +kernel
theorem line15360At16896 : Lite.pack (test table) 16896 96 = true := by decide +kernel
theorem line15360At16992 : Lite.pack (test table) 16992 96 = true := by decide +kernel
theorem line15360At17088 : Lite.pack (test table) 17088 96 = true := by decide +kernel
theorem line15360At17184 : Lite.pack (test table) 17184 96 = true := by decide +kernel
theorem line15360At17280 : Lite.pack (test table) 17280 96 = true := by decide +kernel
theorem line15360At17376 : Lite.pack (test table) 17376 96 = true := by decide +kernel
theorem line15360At17472 : Lite.pack (test table) 17472 96 = true := by decide +kernel
theorem line15360At17568 : Lite.pack (test table) 17568 96 = true := by decide +kernel
theorem line15360At17664 : Lite.pack (test table) 17664 96 = true := by decide +kernel
theorem line15360At17760 : Lite.pack (test table) 17760 96 = true := by decide +kernel
theorem line15360At17856 : Lite.pack (test table) 17856 96 = true := by decide +kernel
theorem line15360At17952 : Lite.pack (test table) 17952 96 = true := by decide +kernel
theorem line15360At18048 : Lite.pack (test table) 18048 96 = true := by decide +kernel
theorem line15360At18144 : Lite.pack (test table) 18144 96 = true := by decide +kernel
theorem line15360At18240 : Lite.pack (test table) 18240 96 = true := by decide +kernel
theorem line15360At18336 : Lite.pack (test table) 18336 96 = true := by decide +kernel

theorem line15360 : Lite.pack (test table) 15360 3072 = true :=
  (Ladder.pair (f:=(test table)) (a:=15360) (b:=16896) (n:=1536) (m:=1536) rfl (Ladder.pair (f:=(test table)) (a:=15360) (b:=16128) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=15360) (b:=15744) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=15360) (b:=15552) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=15360) (b:=15456) (n:=96) (m:=96) rfl line15360At15360 line15360At15456) (Ladder.pair (f:=(test table)) (a:=15552) (b:=15648) (n:=96) (m:=96) rfl line15360At15552 line15360At15648)) (Ladder.pair (f:=(test table)) (a:=15744) (b:=15936) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=15744) (b:=15840) (n:=96) (m:=96) rfl line15360At15744 line15360At15840) (Ladder.pair (f:=(test table)) (a:=15936) (b:=16032) (n:=96) (m:=96) rfl line15360At15936 line15360At16032))) (Ladder.pair (f:=(test table)) (a:=16128) (b:=16512) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=16128) (b:=16320) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=16128) (b:=16224) (n:=96) (m:=96) rfl line15360At16128 line15360At16224) (Ladder.pair (f:=(test table)) (a:=16320) (b:=16416) (n:=96) (m:=96) rfl line15360At16320 line15360At16416)) (Ladder.pair (f:=(test table)) (a:=16512) (b:=16704) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=16512) (b:=16608) (n:=96) (m:=96) rfl line15360At16512 line15360At16608) (Ladder.pair (f:=(test table)) (a:=16704) (b:=16800) (n:=96) (m:=96) rfl line15360At16704 line15360At16800)))) (Ladder.pair (f:=(test table)) (a:=16896) (b:=17664) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=16896) (b:=17280) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=16896) (b:=17088) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=16896) (b:=16992) (n:=96) (m:=96) rfl line15360At16896 line15360At16992) (Ladder.pair (f:=(test table)) (a:=17088) (b:=17184) (n:=96) (m:=96) rfl line15360At17088 line15360At17184)) (Ladder.pair (f:=(test table)) (a:=17280) (b:=17472) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=17280) (b:=17376) (n:=96) (m:=96) rfl line15360At17280 line15360At17376) (Ladder.pair (f:=(test table)) (a:=17472) (b:=17568) (n:=96) (m:=96) rfl line15360At17472 line15360At17568))) (Ladder.pair (f:=(test table)) (a:=17664) (b:=18048) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=17664) (b:=17856) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=17664) (b:=17760) (n:=96) (m:=96) rfl line15360At17664 line15360At17760) (Ladder.pair (f:=(test table)) (a:=17856) (b:=17952) (n:=96) (m:=96) rfl line15360At17856 line15360At17952)) (Ladder.pair (f:=(test table)) (a:=18048) (b:=18240) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=18048) (b:=18144) (n:=96) (m:=96) rfl line15360At18048 line15360At18144) (Ladder.pair (f:=(test table)) (a:=18240) (b:=18336) (n:=96) (m:=96) rfl line15360At18240 line15360At18336)))))

#print axioms line15360

end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
