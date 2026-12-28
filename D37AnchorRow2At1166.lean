module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell2_1166 : block 2 1166 12 := by decide +kernel
theorem cell2_1178 : block 2 1178 12 := by decide +kernel
theorem cell2_1190 : block 2 1190 12 := by decide +kernel
theorem cell2_1202 : block 2 1202 12 := by decide +kernel
theorem cell2_1214 : block 2 1214 12 := by decide +kernel
theorem cell2_1226 : block 2 1226 12 := by decide +kernel
theorem cell2_1238 : block 2 1238 12 := by decide +kernel
theorem cell2_1250 : block 2 1250 12 := by decide +kernel
theorem cell2_1262 : block 2 1262 12 := by decide +kernel
theorem cell2_1274 : block 2 1274 12 := by decide +kernel
theorem cell2_1286 : block 2 1286 12 := by decide +kernel
theorem cell2_1298 : block 2 1298 12 := by decide +kernel
theorem cell2_1310 : block 2 1310 12 := by decide +kernel

theorem Row2At1166 : block 2 1166 156 :=
  (merge (r:=2) (i:=1166) (m:=12) (n:=144) cell2_1166
      (merge (r:=2) (i:=1178) (m:=12) (n:=132) cell2_1178
      (merge (r:=2) (i:=1190) (m:=12) (n:=120) cell2_1190
      (merge (r:=2) (i:=1202) (m:=12) (n:=108) cell2_1202
      (merge (r:=2) (i:=1214) (m:=12) (n:=96) cell2_1214
      (merge (r:=2) (i:=1226) (m:=12) (n:=84) cell2_1226
      (merge (r:=2) (i:=1238) (m:=12) (n:=72) cell2_1238
      (merge (r:=2) (i:=1250) (m:=12) (n:=60) cell2_1250
      (merge (r:=2) (i:=1262) (m:=12) (n:=48) cell2_1262
      (merge (r:=2) (i:=1274) (m:=12) (n:=36) cell2_1274
      (merge (r:=2) (i:=1286) (m:=12) (n:=24) cell2_1286
      (merge (r:=2) (i:=1298) (m:=12) (n:=12) cell2_1298
      cell2_1310))))))))))))
#print axioms Row2At1166
end CollatzLocal.AnchorRaw
end
