module
public import D37DeltaQuadTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem line6144At6144 : Lite.pack (test table) 6144 96 = true := by decide +kernel
theorem line6144At6240 : Lite.pack (test table) 6240 96 = true := by decide +kernel
theorem line6144At6336 : Lite.pack (test table) 6336 96 = true := by decide +kernel
theorem line6144At6432 : Lite.pack (test table) 6432 96 = true := by decide +kernel
theorem line6144At6528 : Lite.pack (test table) 6528 96 = true := by decide +kernel
theorem line6144At6624 : Lite.pack (test table) 6624 96 = true := by decide +kernel
theorem line6144At6720 : Lite.pack (test table) 6720 96 = true := by decide +kernel
theorem line6144At6816 : Lite.pack (test table) 6816 96 = true := by decide +kernel
theorem line6144At6912 : Lite.pack (test table) 6912 96 = true := by decide +kernel
theorem line6144At7008 : Lite.pack (test table) 7008 96 = true := by decide +kernel
theorem line6144At7104 : Lite.pack (test table) 7104 96 = true := by decide +kernel
theorem line6144At7200 : Lite.pack (test table) 7200 96 = true := by decide +kernel
theorem line6144At7296 : Lite.pack (test table) 7296 96 = true := by decide +kernel
theorem line6144At7392 : Lite.pack (test table) 7392 96 = true := by decide +kernel
theorem line6144At7488 : Lite.pack (test table) 7488 96 = true := by decide +kernel
theorem line6144At7584 : Lite.pack (test table) 7584 96 = true := by decide +kernel
theorem line6144At7680 : Lite.pack (test table) 7680 96 = true := by decide +kernel
theorem line6144At7776 : Lite.pack (test table) 7776 96 = true := by decide +kernel
theorem line6144At7872 : Lite.pack (test table) 7872 96 = true := by decide +kernel
theorem line6144At7968 : Lite.pack (test table) 7968 96 = true := by decide +kernel
theorem line6144At8064 : Lite.pack (test table) 8064 96 = true := by decide +kernel
theorem line6144At8160 : Lite.pack (test table) 8160 96 = true := by decide +kernel
theorem line6144At8256 : Lite.pack (test table) 8256 96 = true := by decide +kernel
theorem line6144At8352 : Lite.pack (test table) 8352 96 = true := by decide +kernel
theorem line6144At8448 : Lite.pack (test table) 8448 96 = true := by decide +kernel
theorem line6144At8544 : Lite.pack (test table) 8544 96 = true := by decide +kernel
theorem line6144At8640 : Lite.pack (test table) 8640 96 = true := by decide +kernel
theorem line6144At8736 : Lite.pack (test table) 8736 96 = true := by decide +kernel
theorem line6144At8832 : Lite.pack (test table) 8832 96 = true := by decide +kernel
theorem line6144At8928 : Lite.pack (test table) 8928 96 = true := by decide +kernel
theorem line6144At9024 : Lite.pack (test table) 9024 96 = true := by decide +kernel
theorem line6144At9120 : Lite.pack (test table) 9120 96 = true := by decide +kernel

theorem line6144 : Lite.pack (test table) 6144 3072 = true :=
  (Ladder.pair (f:=(test table)) (a:=6144) (b:=7680) (n:=1536) (m:=1536) rfl (Ladder.pair (f:=(test table)) (a:=6144) (b:=6912) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=6144) (b:=6528) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=6144) (b:=6336) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=6144) (b:=6240) (n:=96) (m:=96) rfl line6144At6144 line6144At6240) (Ladder.pair (f:=(test table)) (a:=6336) (b:=6432) (n:=96) (m:=96) rfl line6144At6336 line6144At6432)) (Ladder.pair (f:=(test table)) (a:=6528) (b:=6720) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=6528) (b:=6624) (n:=96) (m:=96) rfl line6144At6528 line6144At6624) (Ladder.pair (f:=(test table)) (a:=6720) (b:=6816) (n:=96) (m:=96) rfl line6144At6720 line6144At6816))) (Ladder.pair (f:=(test table)) (a:=6912) (b:=7296) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=6912) (b:=7104) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=6912) (b:=7008) (n:=96) (m:=96) rfl line6144At6912 line6144At7008) (Ladder.pair (f:=(test table)) (a:=7104) (b:=7200) (n:=96) (m:=96) rfl line6144At7104 line6144At7200)) (Ladder.pair (f:=(test table)) (a:=7296) (b:=7488) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=7296) (b:=7392) (n:=96) (m:=96) rfl line6144At7296 line6144At7392) (Ladder.pair (f:=(test table)) (a:=7488) (b:=7584) (n:=96) (m:=96) rfl line6144At7488 line6144At7584)))) (Ladder.pair (f:=(test table)) (a:=7680) (b:=8448) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=7680) (b:=8064) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=7680) (b:=7872) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=7680) (b:=7776) (n:=96) (m:=96) rfl line6144At7680 line6144At7776) (Ladder.pair (f:=(test table)) (a:=7872) (b:=7968) (n:=96) (m:=96) rfl line6144At7872 line6144At7968)) (Ladder.pair (f:=(test table)) (a:=8064) (b:=8256) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=8064) (b:=8160) (n:=96) (m:=96) rfl line6144At8064 line6144At8160) (Ladder.pair (f:=(test table)) (a:=8256) (b:=8352) (n:=96) (m:=96) rfl line6144At8256 line6144At8352))) (Ladder.pair (f:=(test table)) (a:=8448) (b:=8832) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=8448) (b:=8640) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=8448) (b:=8544) (n:=96) (m:=96) rfl line6144At8448 line6144At8544) (Ladder.pair (f:=(test table)) (a:=8640) (b:=8736) (n:=96) (m:=96) rfl line6144At8640 line6144At8736)) (Ladder.pair (f:=(test table)) (a:=8832) (b:=9024) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=8832) (b:=8928) (n:=96) (m:=96) rfl line6144At8832 line6144At8928) (Ladder.pair (f:=(test table)) (a:=9024) (b:=9120) (n:=96) (m:=96) rfl line6144At9024 line6144At9120)))))

#print axioms line6144

end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
