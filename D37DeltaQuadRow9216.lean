module
public import D37DeltaQuadTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem line9216At9216 : Lite.pack (test table) 9216 96 = true := by decide +kernel
theorem line9216At9312 : Lite.pack (test table) 9312 96 = true := by decide +kernel
theorem line9216At9408 : Lite.pack (test table) 9408 96 = true := by decide +kernel
theorem line9216At9504 : Lite.pack (test table) 9504 96 = true := by decide +kernel
theorem line9216At9600 : Lite.pack (test table) 9600 96 = true := by decide +kernel
theorem line9216At9696 : Lite.pack (test table) 9696 96 = true := by decide +kernel
theorem line9216At9792 : Lite.pack (test table) 9792 96 = true := by decide +kernel
theorem line9216At9888 : Lite.pack (test table) 9888 96 = true := by decide +kernel
theorem line9216At9984 : Lite.pack (test table) 9984 96 = true := by decide +kernel
theorem line9216At10080 : Lite.pack (test table) 10080 96 = true := by decide +kernel
theorem line9216At10176 : Lite.pack (test table) 10176 96 = true := by decide +kernel
theorem line9216At10272 : Lite.pack (test table) 10272 96 = true := by decide +kernel
theorem line9216At10368 : Lite.pack (test table) 10368 96 = true := by decide +kernel
theorem line9216At10464 : Lite.pack (test table) 10464 96 = true := by decide +kernel
theorem line9216At10560 : Lite.pack (test table) 10560 96 = true := by decide +kernel
theorem line9216At10656 : Lite.pack (test table) 10656 96 = true := by decide +kernel
theorem line9216At10752 : Lite.pack (test table) 10752 96 = true := by decide +kernel
theorem line9216At10848 : Lite.pack (test table) 10848 96 = true := by decide +kernel
theorem line9216At10944 : Lite.pack (test table) 10944 96 = true := by decide +kernel
theorem line9216At11040 : Lite.pack (test table) 11040 96 = true := by decide +kernel
theorem line9216At11136 : Lite.pack (test table) 11136 96 = true := by decide +kernel
theorem line9216At11232 : Lite.pack (test table) 11232 96 = true := by decide +kernel
theorem line9216At11328 : Lite.pack (test table) 11328 96 = true := by decide +kernel
theorem line9216At11424 : Lite.pack (test table) 11424 96 = true := by decide +kernel
theorem line9216At11520 : Lite.pack (test table) 11520 96 = true := by decide +kernel
theorem line9216At11616 : Lite.pack (test table) 11616 96 = true := by decide +kernel
theorem line9216At11712 : Lite.pack (test table) 11712 96 = true := by decide +kernel
theorem line9216At11808 : Lite.pack (test table) 11808 96 = true := by decide +kernel
theorem line9216At11904 : Lite.pack (test table) 11904 96 = true := by decide +kernel
theorem line9216At12000 : Lite.pack (test table) 12000 96 = true := by decide +kernel
theorem line9216At12096 : Lite.pack (test table) 12096 96 = true := by decide +kernel
theorem line9216At12192 : Lite.pack (test table) 12192 96 = true := by decide +kernel

theorem line9216 : Lite.pack (test table) 9216 3072 = true :=
  (Ladder.pair (f:=(test table)) (a:=9216) (b:=10752) (n:=1536) (m:=1536) rfl (Ladder.pair (f:=(test table)) (a:=9216) (b:=9984) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=9216) (b:=9600) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=9216) (b:=9408) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=9216) (b:=9312) (n:=96) (m:=96) rfl line9216At9216 line9216At9312) (Ladder.pair (f:=(test table)) (a:=9408) (b:=9504) (n:=96) (m:=96) rfl line9216At9408 line9216At9504)) (Ladder.pair (f:=(test table)) (a:=9600) (b:=9792) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=9600) (b:=9696) (n:=96) (m:=96) rfl line9216At9600 line9216At9696) (Ladder.pair (f:=(test table)) (a:=9792) (b:=9888) (n:=96) (m:=96) rfl line9216At9792 line9216At9888))) (Ladder.pair (f:=(test table)) (a:=9984) (b:=10368) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=9984) (b:=10176) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=9984) (b:=10080) (n:=96) (m:=96) rfl line9216At9984 line9216At10080) (Ladder.pair (f:=(test table)) (a:=10176) (b:=10272) (n:=96) (m:=96) rfl line9216At10176 line9216At10272)) (Ladder.pair (f:=(test table)) (a:=10368) (b:=10560) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=10368) (b:=10464) (n:=96) (m:=96) rfl line9216At10368 line9216At10464) (Ladder.pair (f:=(test table)) (a:=10560) (b:=10656) (n:=96) (m:=96) rfl line9216At10560 line9216At10656)))) (Ladder.pair (f:=(test table)) (a:=10752) (b:=11520) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=10752) (b:=11136) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=10752) (b:=10944) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=10752) (b:=10848) (n:=96) (m:=96) rfl line9216At10752 line9216At10848) (Ladder.pair (f:=(test table)) (a:=10944) (b:=11040) (n:=96) (m:=96) rfl line9216At10944 line9216At11040)) (Ladder.pair (f:=(test table)) (a:=11136) (b:=11328) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=11136) (b:=11232) (n:=96) (m:=96) rfl line9216At11136 line9216At11232) (Ladder.pair (f:=(test table)) (a:=11328) (b:=11424) (n:=96) (m:=96) rfl line9216At11328 line9216At11424))) (Ladder.pair (f:=(test table)) (a:=11520) (b:=11904) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=11520) (b:=11712) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=11520) (b:=11616) (n:=96) (m:=96) rfl line9216At11520 line9216At11616) (Ladder.pair (f:=(test table)) (a:=11712) (b:=11808) (n:=96) (m:=96) rfl line9216At11712 line9216At11808)) (Ladder.pair (f:=(test table)) (a:=11904) (b:=12096) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=11904) (b:=12000) (n:=96) (m:=96) rfl line9216At11904 line9216At12000) (Ladder.pair (f:=(test table)) (a:=12096) (b:=12192) (n:=96) (m:=96) rfl line9216At12096 line9216At12192)))))

#print axioms line9216

end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
