module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell1_1118 : block 1 1118 12 := by decide +kernel
theorem cell1_1130 : block 1 1130 12 := by decide +kernel
theorem cell1_1142 : block 1 1142 12 := by decide +kernel
theorem cell1_1154 : block 1 1154 12 := by decide +kernel
theorem cell1_1166 : block 1 1166 12 := by decide +kernel
theorem cell1_1178 : block 1 1178 12 := by decide +kernel
theorem cell1_1190 : block 1 1190 12 := by decide +kernel
theorem cell1_1202 : block 1 1202 12 := by decide +kernel
theorem cell1_1214 : block 1 1214 12 := by decide +kernel
theorem cell1_1226 : block 1 1226 12 := by decide +kernel
theorem cell1_1238 : block 1 1238 12 := by decide +kernel
theorem cell1_1250 : block 1 1250 12 := by decide +kernel
theorem cell1_1262 : block 1 1262 12 := by decide +kernel

theorem Row1At1118 : block 1 1118 156 :=
  (merge (r:=1) (i:=1118) (m:=12) (n:=144) cell1_1118
      (merge (r:=1) (i:=1130) (m:=12) (n:=132) cell1_1130
      (merge (r:=1) (i:=1142) (m:=12) (n:=120) cell1_1142
      (merge (r:=1) (i:=1154) (m:=12) (n:=108) cell1_1154
      (merge (r:=1) (i:=1166) (m:=12) (n:=96) cell1_1166
      (merge (r:=1) (i:=1178) (m:=12) (n:=84) cell1_1178
      (merge (r:=1) (i:=1190) (m:=12) (n:=72) cell1_1190
      (merge (r:=1) (i:=1202) (m:=12) (n:=60) cell1_1202
      (merge (r:=1) (i:=1214) (m:=12) (n:=48) cell1_1214
      (merge (r:=1) (i:=1226) (m:=12) (n:=36) cell1_1226
      (merge (r:=1) (i:=1238) (m:=12) (n:=24) cell1_1238
      (merge (r:=1) (i:=1250) (m:=12) (n:=12) cell1_1250
      cell1_1262))))))))))))
#print axioms Row1At1118
end CollatzLocal.AnchorRaw
end
