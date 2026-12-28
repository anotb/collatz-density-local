module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell6_1186 : block 6 1186 12 := by decide +kernel
theorem cell6_1198 : block 6 1198 12 := by decide +kernel
theorem cell6_1210 : block 6 1210 12 := by decide +kernel
theorem cell6_1222 : block 6 1222 12 := by decide +kernel
theorem cell6_1234 : block 6 1234 12 := by decide +kernel
theorem cell6_1246 : block 6 1246 12 := by decide +kernel
theorem cell6_1258 : block 6 1258 12 := by decide +kernel
theorem cell6_1270 : block 6 1270 12 := by decide +kernel
theorem cell6_1282 : block 6 1282 12 := by decide +kernel
theorem cell6_1294 : block 6 1294 12 := by decide +kernel
theorem cell6_1306 : block 6 1306 12 := by decide +kernel
theorem cell6_1318 : block 6 1318 12 := by decide +kernel
theorem cell6_1330 : block 6 1330 12 := by decide +kernel

theorem Row6At1186 : block 6 1186 156 :=
  (merge (r:=6) (i:=1186) (m:=12) (n:=144) cell6_1186
      (merge (r:=6) (i:=1198) (m:=12) (n:=132) cell6_1198
      (merge (r:=6) (i:=1210) (m:=12) (n:=120) cell6_1210
      (merge (r:=6) (i:=1222) (m:=12) (n:=108) cell6_1222
      (merge (r:=6) (i:=1234) (m:=12) (n:=96) cell6_1234
      (merge (r:=6) (i:=1246) (m:=12) (n:=84) cell6_1246
      (merge (r:=6) (i:=1258) (m:=12) (n:=72) cell6_1258
      (merge (r:=6) (i:=1270) (m:=12) (n:=60) cell6_1270
      (merge (r:=6) (i:=1282) (m:=12) (n:=48) cell6_1282
      (merge (r:=6) (i:=1294) (m:=12) (n:=36) cell6_1294
      (merge (r:=6) (i:=1306) (m:=12) (n:=24) cell6_1306
      (merge (r:=6) (i:=1318) (m:=12) (n:=12) cell6_1318
      cell6_1330))))))))))))
#print axioms Row6At1186
end CollatzLocal.AnchorRaw
end
