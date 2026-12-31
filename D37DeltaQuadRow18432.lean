module
public import D37DeltaQuadTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem line18432At18432 : Lite.pack (test table) 18432 96 = true := by decide +kernel
theorem line18432At18528 : Lite.pack (test table) 18528 96 = true := by decide +kernel
theorem line18432At18624 : Lite.pack (test table) 18624 96 = true := by decide +kernel
theorem line18432At18720 : Lite.pack (test table) 18720 96 = true := by decide +kernel
theorem line18432At18816 : Lite.pack (test table) 18816 96 = true := by decide +kernel
theorem line18432At18912 : Lite.pack (test table) 18912 96 = true := by decide +kernel
theorem line18432At19008 : Lite.pack (test table) 19008 96 = true := by decide +kernel
theorem line18432At19104 : Lite.pack (test table) 19104 96 = true := by decide +kernel
theorem line18432At19200 : Lite.pack (test table) 19200 96 = true := by decide +kernel
theorem line18432At19296 : Lite.pack (test table) 19296 96 = true := by decide +kernel
theorem line18432At19392 : Lite.pack (test table) 19392 96 = true := by decide +kernel
theorem line18432At19488 : Lite.pack (test table) 19488 96 = true := by decide +kernel
theorem line18432At19584 : Lite.pack (test table) 19584 96 = true := by decide +kernel
theorem line18432At19680 : Lite.pack (test table) 19680 96 = true := by decide +kernel
theorem line18432At19776 : Lite.pack (test table) 19776 96 = true := by decide +kernel
theorem line18432At19872 : Lite.pack (test table) 19872 96 = true := by decide +kernel
theorem line18432At19968 : Lite.pack (test table) 19968 96 = true := by decide +kernel
theorem line18432At20064 : Lite.pack (test table) 20064 96 = true := by decide +kernel
theorem line18432At20160 : Lite.pack (test table) 20160 96 = true := by decide +kernel
theorem line18432At20256 : Lite.pack (test table) 20256 96 = true := by decide +kernel
theorem line18432At20352 : Lite.pack (test table) 20352 96 = true := by decide +kernel
theorem line18432At20448 : Lite.pack (test table) 20448 96 = true := by decide +kernel
theorem line18432At20544 : Lite.pack (test table) 20544 96 = true := by decide +kernel
theorem line18432At20640 : Lite.pack (test table) 20640 96 = true := by decide +kernel
theorem line18432At20736 : Lite.pack (test table) 20736 96 = true := by decide +kernel
theorem line18432At20832 : Lite.pack (test table) 20832 96 = true := by decide +kernel
theorem line18432At20928 : Lite.pack (test table) 20928 96 = true := by decide +kernel
theorem line18432At21024 : Lite.pack (test table) 21024 96 = true := by decide +kernel
theorem line18432At21120 : Lite.pack (test table) 21120 96 = true := by decide +kernel
theorem line18432At21216 : Lite.pack (test table) 21216 96 = true := by decide +kernel
theorem line18432At21312 : Lite.pack (test table) 21312 96 = true := by decide +kernel
theorem line18432At21408 : Lite.pack (test table) 21408 96 = true := by decide +kernel

theorem line18432 : Lite.pack (test table) 18432 3072 = true :=
  (Ladder.pair (f:=(test table)) (a:=18432) (b:=19968) (n:=1536) (m:=1536) rfl (Ladder.pair (f:=(test table)) (a:=18432) (b:=19200) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=18432) (b:=18816) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=18432) (b:=18624) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=18432) (b:=18528) (n:=96) (m:=96) rfl line18432At18432 line18432At18528) (Ladder.pair (f:=(test table)) (a:=18624) (b:=18720) (n:=96) (m:=96) rfl line18432At18624 line18432At18720)) (Ladder.pair (f:=(test table)) (a:=18816) (b:=19008) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=18816) (b:=18912) (n:=96) (m:=96) rfl line18432At18816 line18432At18912) (Ladder.pair (f:=(test table)) (a:=19008) (b:=19104) (n:=96) (m:=96) rfl line18432At19008 line18432At19104))) (Ladder.pair (f:=(test table)) (a:=19200) (b:=19584) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=19200) (b:=19392) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=19200) (b:=19296) (n:=96) (m:=96) rfl line18432At19200 line18432At19296) (Ladder.pair (f:=(test table)) (a:=19392) (b:=19488) (n:=96) (m:=96) rfl line18432At19392 line18432At19488)) (Ladder.pair (f:=(test table)) (a:=19584) (b:=19776) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=19584) (b:=19680) (n:=96) (m:=96) rfl line18432At19584 line18432At19680) (Ladder.pair (f:=(test table)) (a:=19776) (b:=19872) (n:=96) (m:=96) rfl line18432At19776 line18432At19872)))) (Ladder.pair (f:=(test table)) (a:=19968) (b:=20736) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=19968) (b:=20352) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=19968) (b:=20160) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=19968) (b:=20064) (n:=96) (m:=96) rfl line18432At19968 line18432At20064) (Ladder.pair (f:=(test table)) (a:=20160) (b:=20256) (n:=96) (m:=96) rfl line18432At20160 line18432At20256)) (Ladder.pair (f:=(test table)) (a:=20352) (b:=20544) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=20352) (b:=20448) (n:=96) (m:=96) rfl line18432At20352 line18432At20448) (Ladder.pair (f:=(test table)) (a:=20544) (b:=20640) (n:=96) (m:=96) rfl line18432At20544 line18432At20640))) (Ladder.pair (f:=(test table)) (a:=20736) (b:=21120) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=20736) (b:=20928) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=20736) (b:=20832) (n:=96) (m:=96) rfl line18432At20736 line18432At20832) (Ladder.pair (f:=(test table)) (a:=20928) (b:=21024) (n:=96) (m:=96) rfl line18432At20928 line18432At21024)) (Ladder.pair (f:=(test table)) (a:=21120) (b:=21312) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=21120) (b:=21216) (n:=96) (m:=96) rfl line18432At21120 line18432At21216) (Ladder.pair (f:=(test table)) (a:=21312) (b:=21408) (n:=96) (m:=96) rfl line18432At21312 line18432At21408)))))

#print axioms line18432

end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
