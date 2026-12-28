module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell2_1010 : block 2 1010 12 := by decide +kernel
theorem cell2_1022 : block 2 1022 12 := by decide +kernel
theorem cell2_1034 : block 2 1034 12 := by decide +kernel
theorem cell2_1046 : block 2 1046 12 := by decide +kernel
theorem cell2_1058 : block 2 1058 12 := by decide +kernel
theorem cell2_1070 : block 2 1070 12 := by decide +kernel
theorem cell2_1082 : block 2 1082 12 := by decide +kernel
theorem cell2_1094 : block 2 1094 12 := by decide +kernel
theorem cell2_1106 : block 2 1106 12 := by decide +kernel
theorem cell2_1118 : block 2 1118 12 := by decide +kernel
theorem cell2_1130 : block 2 1130 12 := by decide +kernel
theorem cell2_1142 : block 2 1142 12 := by decide +kernel
theorem cell2_1154 : block 2 1154 12 := by decide +kernel

theorem Row2At1010 : block 2 1010 156 :=
  (merge (r:=2) (i:=1010) (m:=12) (n:=144) cell2_1010
      (merge (r:=2) (i:=1022) (m:=12) (n:=132) cell2_1022
      (merge (r:=2) (i:=1034) (m:=12) (n:=120) cell2_1034
      (merge (r:=2) (i:=1046) (m:=12) (n:=108) cell2_1046
      (merge (r:=2) (i:=1058) (m:=12) (n:=96) cell2_1058
      (merge (r:=2) (i:=1070) (m:=12) (n:=84) cell2_1070
      (merge (r:=2) (i:=1082) (m:=12) (n:=72) cell2_1082
      (merge (r:=2) (i:=1094) (m:=12) (n:=60) cell2_1094
      (merge (r:=2) (i:=1106) (m:=12) (n:=48) cell2_1106
      (merge (r:=2) (i:=1118) (m:=12) (n:=36) cell2_1118
      (merge (r:=2) (i:=1130) (m:=12) (n:=24) cell2_1130
      (merge (r:=2) (i:=1142) (m:=12) (n:=12) cell2_1142
      cell2_1154))))))))))))
#print axioms Row2At1010
end CollatzLocal.AnchorRaw
end
