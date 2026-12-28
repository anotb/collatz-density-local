module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell2_1322 : block 2 1322 12 := by decide +kernel
theorem cell2_1334 : block 2 1334 12 := by decide +kernel
theorem cell2_1346 : block 2 1346 12 := by decide +kernel
theorem cell2_1358 : block 2 1358 12 := by decide +kernel
theorem cell2_1370 : block 2 1370 12 := by decide +kernel
theorem cell2_1382 : block 2 1382 10 := by decide +kernel

theorem Row2At1322 : block 2 1322 70 :=
  (merge (r:=2) (i:=1322) (m:=12) (n:=58) cell2_1322
      (merge (r:=2) (i:=1334) (m:=12) (n:=46) cell2_1334
      (merge (r:=2) (i:=1346) (m:=12) (n:=34) cell2_1346
      (merge (r:=2) (i:=1358) (m:=12) (n:=22) cell2_1358
      (merge (r:=2) (i:=1370) (m:=12) (n:=10) cell2_1370
      cell2_1382)))))
#print axioms Row2At1322
end CollatzLocal.AnchorRaw
end
