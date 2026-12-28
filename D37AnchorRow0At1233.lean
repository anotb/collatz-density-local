module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell0_1233 : block 0 1233 12 := by decide +kernel
theorem cell0_1245 : block 0 1245 12 := by decide +kernel
theorem cell0_1257 : block 0 1257 12 := by decide +kernel
theorem cell0_1269 : block 0 1269 12 := by decide +kernel
theorem cell0_1281 : block 0 1281 12 := by decide +kernel
theorem cell0_1293 : block 0 1293 12 := by decide +kernel
theorem cell0_1305 : block 0 1305 12 := by decide +kernel
theorem cell0_1317 : block 0 1317 12 := by decide +kernel
theorem cell0_1329 : block 0 1329 12 := by decide +kernel
theorem cell0_1341 : block 0 1341 12 := by decide +kernel
theorem cell0_1353 : block 0 1353 12 := by decide +kernel
theorem cell0_1365 : block 0 1365 12 := by decide +kernel
theorem cell0_1377 : block 0 1377 12 := by decide +kernel

theorem Row0At1233 : block 0 1233 156 :=
  (merge (r:=0) (i:=1233) (m:=12) (n:=144) cell0_1233
      (merge (r:=0) (i:=1245) (m:=12) (n:=132) cell0_1245
      (merge (r:=0) (i:=1257) (m:=12) (n:=120) cell0_1257
      (merge (r:=0) (i:=1269) (m:=12) (n:=108) cell0_1269
      (merge (r:=0) (i:=1281) (m:=12) (n:=96) cell0_1281
      (merge (r:=0) (i:=1293) (m:=12) (n:=84) cell0_1293
      (merge (r:=0) (i:=1305) (m:=12) (n:=72) cell0_1305
      (merge (r:=0) (i:=1317) (m:=12) (n:=60) cell0_1317
      (merge (r:=0) (i:=1329) (m:=12) (n:=48) cell0_1329
      (merge (r:=0) (i:=1341) (m:=12) (n:=36) cell0_1341
      (merge (r:=0) (i:=1353) (m:=12) (n:=24) cell0_1353
      (merge (r:=0) (i:=1365) (m:=12) (n:=12) cell0_1365
      cell0_1377))))))))))))
#print axioms Row0At1233
end CollatzLocal.AnchorRaw
end
