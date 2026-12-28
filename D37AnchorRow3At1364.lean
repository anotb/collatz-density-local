module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell3_1364 : block 3 1364 12 := by decide +kernel
theorem cell3_1376 : block 3 1376 12 := by decide +kernel
theorem cell3_1388 : block 3 1388 4 := by decide +kernel

theorem Row3At1364 : block 3 1364 28 :=
  (merge (r:=3) (i:=1364) (m:=12) (n:=16) cell3_1364
      (merge (r:=3) (i:=1376) (m:=12) (n:=4) cell3_1376
      cell3_1388))
#print axioms Row3At1364
end CollatzLocal.AnchorRaw
end
