module
public import D37DeltaQuadTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem line3072At3072 : Lite.pack (test table) 3072 96 = true := by decide +kernel
theorem line3072At3168 : Lite.pack (test table) 3168 96 = true := by decide +kernel
theorem line3072At3264 : Lite.pack (test table) 3264 96 = true := by decide +kernel
theorem line3072At3360 : Lite.pack (test table) 3360 96 = true := by decide +kernel
theorem line3072At3456 : Lite.pack (test table) 3456 96 = true := by decide +kernel
theorem line3072At3552 : Lite.pack (test table) 3552 96 = true := by decide +kernel
theorem line3072At3648 : Lite.pack (test table) 3648 96 = true := by decide +kernel
theorem line3072At3744 : Lite.pack (test table) 3744 96 = true := by decide +kernel
theorem line3072At3840 : Lite.pack (test table) 3840 96 = true := by decide +kernel
theorem line3072At3936 : Lite.pack (test table) 3936 96 = true := by decide +kernel
theorem line3072At4032 : Lite.pack (test table) 4032 96 = true := by decide +kernel
theorem line3072At4128 : Lite.pack (test table) 4128 96 = true := by decide +kernel
theorem line3072At4224 : Lite.pack (test table) 4224 96 = true := by decide +kernel
theorem line3072At4320 : Lite.pack (test table) 4320 96 = true := by decide +kernel
theorem line3072At4416 : Lite.pack (test table) 4416 96 = true := by decide +kernel
theorem line3072At4512 : Lite.pack (test table) 4512 96 = true := by decide +kernel
theorem line3072At4608 : Lite.pack (test table) 4608 96 = true := by decide +kernel
theorem line3072At4704 : Lite.pack (test table) 4704 96 = true := by decide +kernel
theorem line3072At4800 : Lite.pack (test table) 4800 96 = true := by decide +kernel
theorem line3072At4896 : Lite.pack (test table) 4896 96 = true := by decide +kernel
theorem line3072At4992 : Lite.pack (test table) 4992 96 = true := by decide +kernel
theorem line3072At5088 : Lite.pack (test table) 5088 96 = true := by decide +kernel
theorem line3072At5184 : Lite.pack (test table) 5184 96 = true := by decide +kernel
theorem line3072At5280 : Lite.pack (test table) 5280 96 = true := by decide +kernel
theorem line3072At5376 : Lite.pack (test table) 5376 96 = true := by decide +kernel
theorem line3072At5472 : Lite.pack (test table) 5472 96 = true := by decide +kernel
theorem line3072At5568 : Lite.pack (test table) 5568 96 = true := by decide +kernel
theorem line3072At5664 : Lite.pack (test table) 5664 96 = true := by decide +kernel
theorem line3072At5760 : Lite.pack (test table) 5760 96 = true := by decide +kernel
theorem line3072At5856 : Lite.pack (test table) 5856 96 = true := by decide +kernel
theorem line3072At5952 : Lite.pack (test table) 5952 96 = true := by decide +kernel
theorem line3072At6048 : Lite.pack (test table) 6048 96 = true := by decide +kernel

theorem line3072 : Lite.pack (test table) 3072 3072 = true :=
  (Ladder.pair (f:=(test table)) (a:=3072) (b:=4608) (n:=1536) (m:=1536) rfl (Ladder.pair (f:=(test table)) (a:=3072) (b:=3840) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=3072) (b:=3456) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=3072) (b:=3264) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=3072) (b:=3168) (n:=96) (m:=96) rfl line3072At3072 line3072At3168) (Ladder.pair (f:=(test table)) (a:=3264) (b:=3360) (n:=96) (m:=96) rfl line3072At3264 line3072At3360)) (Ladder.pair (f:=(test table)) (a:=3456) (b:=3648) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=3456) (b:=3552) (n:=96) (m:=96) rfl line3072At3456 line3072At3552) (Ladder.pair (f:=(test table)) (a:=3648) (b:=3744) (n:=96) (m:=96) rfl line3072At3648 line3072At3744))) (Ladder.pair (f:=(test table)) (a:=3840) (b:=4224) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=3840) (b:=4032) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=3840) (b:=3936) (n:=96) (m:=96) rfl line3072At3840 line3072At3936) (Ladder.pair (f:=(test table)) (a:=4032) (b:=4128) (n:=96) (m:=96) rfl line3072At4032 line3072At4128)) (Ladder.pair (f:=(test table)) (a:=4224) (b:=4416) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=4224) (b:=4320) (n:=96) (m:=96) rfl line3072At4224 line3072At4320) (Ladder.pair (f:=(test table)) (a:=4416) (b:=4512) (n:=96) (m:=96) rfl line3072At4416 line3072At4512)))) (Ladder.pair (f:=(test table)) (a:=4608) (b:=5376) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=4608) (b:=4992) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=4608) (b:=4800) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=4608) (b:=4704) (n:=96) (m:=96) rfl line3072At4608 line3072At4704) (Ladder.pair (f:=(test table)) (a:=4800) (b:=4896) (n:=96) (m:=96) rfl line3072At4800 line3072At4896)) (Ladder.pair (f:=(test table)) (a:=4992) (b:=5184) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=4992) (b:=5088) (n:=96) (m:=96) rfl line3072At4992 line3072At5088) (Ladder.pair (f:=(test table)) (a:=5184) (b:=5280) (n:=96) (m:=96) rfl line3072At5184 line3072At5280))) (Ladder.pair (f:=(test table)) (a:=5376) (b:=5760) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=5376) (b:=5568) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=5376) (b:=5472) (n:=96) (m:=96) rfl line3072At5376 line3072At5472) (Ladder.pair (f:=(test table)) (a:=5568) (b:=5664) (n:=96) (m:=96) rfl line3072At5568 line3072At5664)) (Ladder.pair (f:=(test table)) (a:=5760) (b:=5952) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=5760) (b:=5856) (n:=96) (m:=96) rfl line3072At5760 line3072At5856) (Ladder.pair (f:=(test table)) (a:=5952) (b:=6048) (n:=96) (m:=96) rfl line3072At5952 line3072At6048)))))

#print axioms line3072

end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
