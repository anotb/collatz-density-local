module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell4_1095 : block 4 1095 12 := by decide +kernel
theorem cell4_1107 : block 4 1107 12 := by decide +kernel
theorem cell4_1119 : block 4 1119 12 := by decide +kernel
theorem cell4_1131 : block 4 1131 12 := by decide +kernel
theorem cell4_1143 : block 4 1143 12 := by decide +kernel
theorem cell4_1155 : block 4 1155 12 := by decide +kernel
theorem cell4_1167 : block 4 1167 12 := by decide +kernel
theorem cell4_1179 : block 4 1179 12 := by decide +kernel
theorem cell4_1191 : block 4 1191 12 := by decide +kernel
theorem cell4_1203 : block 4 1203 12 := by decide +kernel
theorem cell4_1215 : block 4 1215 12 := by decide +kernel
theorem cell4_1227 : block 4 1227 12 := by decide +kernel
theorem cell4_1239 : block 4 1239 12 := by decide +kernel

theorem Row4At1095 : block 4 1095 156 :=
  (merge (r:=4) (i:=1095) (m:=12) (n:=144) cell4_1095
      (merge (r:=4) (i:=1107) (m:=12) (n:=132) cell4_1107
      (merge (r:=4) (i:=1119) (m:=12) (n:=120) cell4_1119
      (merge (r:=4) (i:=1131) (m:=12) (n:=108) cell4_1131
      (merge (r:=4) (i:=1143) (m:=12) (n:=96) cell4_1143
      (merge (r:=4) (i:=1155) (m:=12) (n:=84) cell4_1155
      (merge (r:=4) (i:=1167) (m:=12) (n:=72) cell4_1167
      (merge (r:=4) (i:=1179) (m:=12) (n:=60) cell4_1179
      (merge (r:=4) (i:=1191) (m:=12) (n:=48) cell4_1191
      (merge (r:=4) (i:=1203) (m:=12) (n:=36) cell4_1203
      (merge (r:=4) (i:=1215) (m:=12) (n:=24) cell4_1215
      (merge (r:=4) (i:=1227) (m:=12) (n:=12) cell4_1227
      cell4_1239))))))))))))
#print axioms Row4At1095
end CollatzLocal.AnchorRaw
end
