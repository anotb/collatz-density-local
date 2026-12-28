module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell0_1077 : block 0 1077 12 := by decide +kernel
theorem cell0_1089 : block 0 1089 12 := by decide +kernel
theorem cell0_1101 : block 0 1101 12 := by decide +kernel
theorem cell0_1113 : block 0 1113 12 := by decide +kernel
theorem cell0_1125 : block 0 1125 12 := by decide +kernel
theorem cell0_1137 : block 0 1137 12 := by decide +kernel
theorem cell0_1149 : block 0 1149 12 := by decide +kernel
theorem cell0_1161 : block 0 1161 12 := by decide +kernel
theorem cell0_1173 : block 0 1173 12 := by decide +kernel
theorem cell0_1185 : block 0 1185 12 := by decide +kernel
theorem cell0_1197 : block 0 1197 12 := by decide +kernel
theorem cell0_1209 : block 0 1209 12 := by decide +kernel
theorem cell0_1221 : block 0 1221 12 := by decide +kernel

theorem Row0At1077 : block 0 1077 156 :=
  (merge (r:=0) (i:=1077) (m:=12) (n:=144) cell0_1077
      (merge (r:=0) (i:=1089) (m:=12) (n:=132) cell0_1089
      (merge (r:=0) (i:=1101) (m:=12) (n:=120) cell0_1101
      (merge (r:=0) (i:=1113) (m:=12) (n:=108) cell0_1113
      (merge (r:=0) (i:=1125) (m:=12) (n:=96) cell0_1125
      (merge (r:=0) (i:=1137) (m:=12) (n:=84) cell0_1137
      (merge (r:=0) (i:=1149) (m:=12) (n:=72) cell0_1149
      (merge (r:=0) (i:=1161) (m:=12) (n:=60) cell0_1161
      (merge (r:=0) (i:=1173) (m:=12) (n:=48) cell0_1173
      (merge (r:=0) (i:=1185) (m:=12) (n:=36) cell0_1185
      (merge (r:=0) (i:=1197) (m:=12) (n:=24) cell0_1197
      (merge (r:=0) (i:=1209) (m:=12) (n:=12) cell0_1209
      cell0_1221))))))))))))
#print axioms Row0At1077
end CollatzLocal.AnchorRaw
end
