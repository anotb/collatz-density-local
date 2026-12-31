module
public import D37DeltaQuadTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem line21504At21504 : Lite.pack (test table) 21504 96 = true := by decide +kernel
theorem line21504At21600 : Lite.pack (test table) 21600 96 = true := by decide +kernel
theorem line21504At21696 : Lite.pack (test table) 21696 96 = true := by decide +kernel
theorem line21504At21792 : Lite.pack (test table) 21792 96 = true := by decide +kernel
theorem line21504At21888 : Lite.pack (test table) 21888 96 = true := by decide +kernel
theorem line21504At21984 : Lite.pack (test table) 21984 96 = true := by decide +kernel
theorem line21504At22080 : Lite.pack (test table) 22080 96 = true := by decide +kernel
theorem line21504At22176 : Lite.pack (test table) 22176 96 = true := by decide +kernel
theorem line21504At22272 : Lite.pack (test table) 22272 96 = true := by decide +kernel
theorem line21504At22368 : Lite.pack (test table) 22368 96 = true := by decide +kernel
theorem line21504At22464 : Lite.pack (test table) 22464 96 = true := by decide +kernel
theorem line21504At22560 : Lite.pack (test table) 22560 96 = true := by decide +kernel
theorem line21504At22656 : Lite.pack (test table) 22656 96 = true := by decide +kernel
theorem line21504At22752 : Lite.pack (test table) 22752 96 = true := by decide +kernel
theorem line21504At22848 : Lite.pack (test table) 22848 96 = true := by decide +kernel
theorem line21504At22944 : Lite.pack (test table) 22944 96 = true := by decide +kernel
theorem line21504At23040 : Lite.pack (test table) 23040 96 = true := by decide +kernel
theorem line21504At23136 : Lite.pack (test table) 23136 96 = true := by decide +kernel
theorem line21504At23232 : Lite.pack (test table) 23232 96 = true := by decide +kernel
theorem line21504At23328 : Lite.pack (test table) 23328 96 = true := by decide +kernel
theorem line21504At23424 : Lite.pack (test table) 23424 96 = true := by decide +kernel
theorem line21504At23520 : Lite.pack (test table) 23520 96 = true := by decide +kernel
theorem line21504At23616 : Lite.pack (test table) 23616 96 = true := by decide +kernel
theorem line21504At23712 : Lite.pack (test table) 23712 96 = true := by decide +kernel
theorem line21504At23808 : Lite.pack (test table) 23808 96 = true := by decide +kernel
theorem line21504At23904 : Lite.pack (test table) 23904 96 = true := by decide +kernel
theorem line21504At24000 : Lite.pack (test table) 24000 96 = true := by decide +kernel
theorem line21504At24096 : Lite.pack (test table) 24096 96 = true := by decide +kernel
theorem line21504At24192 : Lite.pack (test table) 24192 96 = true := by decide +kernel
theorem line21504At24288 : Lite.pack (test table) 24288 96 = true := by decide +kernel
theorem line21504At24384 : Lite.pack (test table) 24384 96 = true := by decide +kernel
theorem line21504At24480 : Lite.pack (test table) 24480 96 = true := by decide +kernel

theorem line21504 : Lite.pack (test table) 21504 3072 = true :=
  (Ladder.pair (f:=(test table)) (a:=21504) (b:=23040) (n:=1536) (m:=1536) rfl (Ladder.pair (f:=(test table)) (a:=21504) (b:=22272) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=21504) (b:=21888) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=21504) (b:=21696) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=21504) (b:=21600) (n:=96) (m:=96) rfl line21504At21504 line21504At21600) (Ladder.pair (f:=(test table)) (a:=21696) (b:=21792) (n:=96) (m:=96) rfl line21504At21696 line21504At21792)) (Ladder.pair (f:=(test table)) (a:=21888) (b:=22080) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=21888) (b:=21984) (n:=96) (m:=96) rfl line21504At21888 line21504At21984) (Ladder.pair (f:=(test table)) (a:=22080) (b:=22176) (n:=96) (m:=96) rfl line21504At22080 line21504At22176))) (Ladder.pair (f:=(test table)) (a:=22272) (b:=22656) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=22272) (b:=22464) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=22272) (b:=22368) (n:=96) (m:=96) rfl line21504At22272 line21504At22368) (Ladder.pair (f:=(test table)) (a:=22464) (b:=22560) (n:=96) (m:=96) rfl line21504At22464 line21504At22560)) (Ladder.pair (f:=(test table)) (a:=22656) (b:=22848) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=22656) (b:=22752) (n:=96) (m:=96) rfl line21504At22656 line21504At22752) (Ladder.pair (f:=(test table)) (a:=22848) (b:=22944) (n:=96) (m:=96) rfl line21504At22848 line21504At22944)))) (Ladder.pair (f:=(test table)) (a:=23040) (b:=23808) (n:=768) (m:=768) rfl (Ladder.pair (f:=(test table)) (a:=23040) (b:=23424) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=23040) (b:=23232) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=23040) (b:=23136) (n:=96) (m:=96) rfl line21504At23040 line21504At23136) (Ladder.pair (f:=(test table)) (a:=23232) (b:=23328) (n:=96) (m:=96) rfl line21504At23232 line21504At23328)) (Ladder.pair (f:=(test table)) (a:=23424) (b:=23616) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=23424) (b:=23520) (n:=96) (m:=96) rfl line21504At23424 line21504At23520) (Ladder.pair (f:=(test table)) (a:=23616) (b:=23712) (n:=96) (m:=96) rfl line21504At23616 line21504At23712))) (Ladder.pair (f:=(test table)) (a:=23808) (b:=24192) (n:=384) (m:=384) rfl (Ladder.pair (f:=(test table)) (a:=23808) (b:=24000) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=23808) (b:=23904) (n:=96) (m:=96) rfl line21504At23808 line21504At23904) (Ladder.pair (f:=(test table)) (a:=24000) (b:=24096) (n:=96) (m:=96) rfl line21504At24000 line21504At24096)) (Ladder.pair (f:=(test table)) (a:=24192) (b:=24384) (n:=192) (m:=192) rfl (Ladder.pair (f:=(test table)) (a:=24192) (b:=24288) (n:=96) (m:=96) rfl line21504At24192 line21504At24288) (Ladder.pair (f:=(test table)) (a:=24384) (b:=24480) (n:=96) (m:=96) rfl line21504At24384 line21504At24480)))))

#print axioms line21504

end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
