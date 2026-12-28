module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell1_1274 : block 1 1274 12 := by decide +kernel
theorem cell1_1286 : block 1 1286 12 := by decide +kernel
theorem cell1_1298 : block 1 1298 12 := by decide +kernel
theorem cell1_1310 : block 1 1310 12 := by decide +kernel
theorem cell1_1322 : block 1 1322 12 := by decide +kernel
theorem cell1_1334 : block 1 1334 12 := by decide +kernel
theorem cell1_1346 : block 1 1346 12 := by decide +kernel
theorem cell1_1358 : block 1 1358 12 := by decide +kernel
theorem cell1_1370 : block 1 1370 12 := by decide +kernel
theorem cell1_1382 : block 1 1382 10 := by decide +kernel

theorem Row1At1274 : block 1 1274 118 :=
  (merge (r:=1) (i:=1274) (m:=12) (n:=106) cell1_1274
      (merge (r:=1) (i:=1286) (m:=12) (n:=94) cell1_1286
      (merge (r:=1) (i:=1298) (m:=12) (n:=82) cell1_1298
      (merge (r:=1) (i:=1310) (m:=12) (n:=70) cell1_1310
      (merge (r:=1) (i:=1322) (m:=12) (n:=58) cell1_1322
      (merge (r:=1) (i:=1334) (m:=12) (n:=46) cell1_1334
      (merge (r:=1) (i:=1346) (m:=12) (n:=34) cell1_1346
      (merge (r:=1) (i:=1358) (m:=12) (n:=22) cell1_1358
      (merge (r:=1) (i:=1370) (m:=12) (n:=10) cell1_1370
      cell1_1382)))))))))
#print axioms Row1At1274
end CollatzLocal.AnchorRaw
end
