module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell3_1052 : block 3 1052 12 := by decide +kernel
theorem cell3_1064 : block 3 1064 12 := by decide +kernel
theorem cell3_1076 : block 3 1076 12 := by decide +kernel
theorem cell3_1088 : block 3 1088 12 := by decide +kernel
theorem cell3_1100 : block 3 1100 12 := by decide +kernel
theorem cell3_1112 : block 3 1112 12 := by decide +kernel
theorem cell3_1124 : block 3 1124 12 := by decide +kernel
theorem cell3_1136 : block 3 1136 12 := by decide +kernel
theorem cell3_1148 : block 3 1148 12 := by decide +kernel
theorem cell3_1160 : block 3 1160 12 := by decide +kernel
theorem cell3_1172 : block 3 1172 12 := by decide +kernel
theorem cell3_1184 : block 3 1184 12 := by decide +kernel
theorem cell3_1196 : block 3 1196 12 := by decide +kernel

theorem Row3At1052 : block 3 1052 156 :=
  (merge (r:=3) (i:=1052) (m:=12) (n:=144) cell3_1052
      (merge (r:=3) (i:=1064) (m:=12) (n:=132) cell3_1064
      (merge (r:=3) (i:=1076) (m:=12) (n:=120) cell3_1076
      (merge (r:=3) (i:=1088) (m:=12) (n:=108) cell3_1088
      (merge (r:=3) (i:=1100) (m:=12) (n:=96) cell3_1100
      (merge (r:=3) (i:=1112) (m:=12) (n:=84) cell3_1112
      (merge (r:=3) (i:=1124) (m:=12) (n:=72) cell3_1124
      (merge (r:=3) (i:=1136) (m:=12) (n:=60) cell3_1136
      (merge (r:=3) (i:=1148) (m:=12) (n:=48) cell3_1148
      (merge (r:=3) (i:=1160) (m:=12) (n:=36) cell3_1160
      (merge (r:=3) (i:=1172) (m:=12) (n:=24) cell3_1172
      (merge (r:=3) (i:=1184) (m:=12) (n:=12) cell3_1184
      cell3_1196))))))))))))
#print axioms Row3At1052
end CollatzLocal.AnchorRaw
end
