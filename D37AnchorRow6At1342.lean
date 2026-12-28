module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell6_1342 : block 6 1342 12 := by decide +kernel
theorem cell6_1354 : block 6 1354 12 := by decide +kernel
theorem cell6_1366 : block 6 1366 12 := by decide +kernel
theorem cell6_1378 : block 6 1378 12 := by decide +kernel
theorem cell6_1390 : block 6 1390 2 := by decide +kernel

theorem Row6At1342 : block 6 1342 50 :=
  (merge (r:=6) (i:=1342) (m:=12) (n:=38) cell6_1342
      (merge (r:=6) (i:=1354) (m:=12) (n:=26) cell6_1354
      (merge (r:=6) (i:=1366) (m:=12) (n:=14) cell6_1366
      (merge (r:=6) (i:=1378) (m:=12) (n:=2) cell6_1378
      cell6_1390))))
#print axioms Row6At1342
end CollatzLocal.AnchorRaw
end
