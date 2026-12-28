module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell5_1296 : block 5 1296 12 := by decide +kernel
theorem cell5_1308 : block 5 1308 12 := by decide +kernel
theorem cell5_1320 : block 5 1320 12 := by decide +kernel
theorem cell5_1332 : block 5 1332 12 := by decide +kernel
theorem cell5_1344 : block 5 1344 12 := by decide +kernel
theorem cell5_1356 : block 5 1356 12 := by decide +kernel
theorem cell5_1368 : block 5 1368 12 := by decide +kernel
theorem cell5_1380 : block 5 1380 12 := by decide +kernel

theorem Row5At1296 : block 5 1296 96 :=
  (merge (r:=5) (i:=1296) (m:=12) (n:=84) cell5_1296
      (merge (r:=5) (i:=1308) (m:=12) (n:=72) cell5_1308
      (merge (r:=5) (i:=1320) (m:=12) (n:=60) cell5_1320
      (merge (r:=5) (i:=1332) (m:=12) (n:=48) cell5_1332
      (merge (r:=5) (i:=1344) (m:=12) (n:=36) cell5_1344
      (merge (r:=5) (i:=1356) (m:=12) (n:=24) cell5_1356
      (merge (r:=5) (i:=1368) (m:=12) (n:=12) cell5_1368
      cell5_1380)))))))
#print axioms Row5At1296
end CollatzLocal.AnchorRaw
end
