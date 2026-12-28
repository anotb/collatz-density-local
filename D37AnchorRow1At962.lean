module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell1_962 : block 1 962 12 := by decide +kernel
theorem cell1_974 : block 1 974 12 := by decide +kernel
theorem cell1_986 : block 1 986 12 := by decide +kernel
theorem cell1_998 : block 1 998 12 := by decide +kernel
theorem cell1_1010 : block 1 1010 12 := by decide +kernel
theorem cell1_1022 : block 1 1022 12 := by decide +kernel
theorem cell1_1034 : block 1 1034 12 := by decide +kernel
theorem cell1_1046 : block 1 1046 12 := by decide +kernel
theorem cell1_1058 : block 1 1058 12 := by decide +kernel
theorem cell1_1070 : block 1 1070 12 := by decide +kernel
theorem cell1_1082 : block 1 1082 12 := by decide +kernel
theorem cell1_1094 : block 1 1094 12 := by decide +kernel
theorem cell1_1106 : block 1 1106 12 := by decide +kernel

theorem Row1At962 : block 1 962 156 :=
  (merge (r:=1) (i:=962) (m:=12) (n:=144) cell1_962
      (merge (r:=1) (i:=974) (m:=12) (n:=132) cell1_974
      (merge (r:=1) (i:=986) (m:=12) (n:=120) cell1_986
      (merge (r:=1) (i:=998) (m:=12) (n:=108) cell1_998
      (merge (r:=1) (i:=1010) (m:=12) (n:=96) cell1_1010
      (merge (r:=1) (i:=1022) (m:=12) (n:=84) cell1_1022
      (merge (r:=1) (i:=1034) (m:=12) (n:=72) cell1_1034
      (merge (r:=1) (i:=1046) (m:=12) (n:=60) cell1_1046
      (merge (r:=1) (i:=1058) (m:=12) (n:=48) cell1_1058
      (merge (r:=1) (i:=1070) (m:=12) (n:=36) cell1_1070
      (merge (r:=1) (i:=1082) (m:=12) (n:=24) cell1_1082
      (merge (r:=1) (i:=1094) (m:=12) (n:=12) cell1_1094
      cell1_1106))))))))))))
#print axioms Row1At962
end CollatzLocal.AnchorRaw
end
