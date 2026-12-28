module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell4_1251 : block 4 1251 12 := by decide +kernel
theorem cell4_1263 : block 4 1263 12 := by decide +kernel
theorem cell4_1275 : block 4 1275 12 := by decide +kernel
theorem cell4_1287 : block 4 1287 12 := by decide +kernel
theorem cell4_1299 : block 4 1299 12 := by decide +kernel
theorem cell4_1311 : block 4 1311 12 := by decide +kernel
theorem cell4_1323 : block 4 1323 12 := by decide +kernel
theorem cell4_1335 : block 4 1335 12 := by decide +kernel
theorem cell4_1347 : block 4 1347 12 := by decide +kernel
theorem cell4_1359 : block 4 1359 12 := by decide +kernel
theorem cell4_1371 : block 4 1371 12 := by decide +kernel
theorem cell4_1383 : block 4 1383 9 := by decide +kernel

theorem Row4At1251 : block 4 1251 141 :=
  (merge (r:=4) (i:=1251) (m:=12) (n:=129) cell4_1251
      (merge (r:=4) (i:=1263) (m:=12) (n:=117) cell4_1263
      (merge (r:=4) (i:=1275) (m:=12) (n:=105) cell4_1275
      (merge (r:=4) (i:=1287) (m:=12) (n:=93) cell4_1287
      (merge (r:=4) (i:=1299) (m:=12) (n:=81) cell4_1299
      (merge (r:=4) (i:=1311) (m:=12) (n:=69) cell4_1311
      (merge (r:=4) (i:=1323) (m:=12) (n:=57) cell4_1323
      (merge (r:=4) (i:=1335) (m:=12) (n:=45) cell4_1335
      (merge (r:=4) (i:=1347) (m:=12) (n:=33) cell4_1347
      (merge (r:=4) (i:=1359) (m:=12) (n:=21) cell4_1359
      (merge (r:=4) (i:=1371) (m:=12) (n:=9) cell4_1371
      cell4_1383)))))))))))
#print axioms Row4At1251
end CollatzLocal.AnchorRaw
end
