module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell3_1208 : block 3 1208 12 := by decide +kernel
theorem cell3_1220 : block 3 1220 12 := by decide +kernel
theorem cell3_1232 : block 3 1232 12 := by decide +kernel
theorem cell3_1244 : block 3 1244 12 := by decide +kernel
theorem cell3_1256 : block 3 1256 12 := by decide +kernel
theorem cell3_1268 : block 3 1268 12 := by decide +kernel
theorem cell3_1280 : block 3 1280 12 := by decide +kernel
theorem cell3_1292 : block 3 1292 12 := by decide +kernel
theorem cell3_1304 : block 3 1304 12 := by decide +kernel
theorem cell3_1316 : block 3 1316 12 := by decide +kernel
theorem cell3_1328 : block 3 1328 12 := by decide +kernel
theorem cell3_1340 : block 3 1340 12 := by decide +kernel
theorem cell3_1352 : block 3 1352 12 := by decide +kernel

theorem Row3At1208 : block 3 1208 156 :=
  (merge (r:=3) (i:=1208) (m:=12) (n:=144) cell3_1208
      (merge (r:=3) (i:=1220) (m:=12) (n:=132) cell3_1220
      (merge (r:=3) (i:=1232) (m:=12) (n:=120) cell3_1232
      (merge (r:=3) (i:=1244) (m:=12) (n:=108) cell3_1244
      (merge (r:=3) (i:=1256) (m:=12) (n:=96) cell3_1256
      (merge (r:=3) (i:=1268) (m:=12) (n:=84) cell3_1268
      (merge (r:=3) (i:=1280) (m:=12) (n:=72) cell3_1280
      (merge (r:=3) (i:=1292) (m:=12) (n:=60) cell3_1292
      (merge (r:=3) (i:=1304) (m:=12) (n:=48) cell3_1304
      (merge (r:=3) (i:=1316) (m:=12) (n:=36) cell3_1316
      (merge (r:=3) (i:=1328) (m:=12) (n:=24) cell3_1328
      (merge (r:=3) (i:=1340) (m:=12) (n:=12) cell3_1340
      cell3_1352))))))))))))
#print axioms Row3At1208
end CollatzLocal.AnchorRaw
end
