module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell5_1140 : block 5 1140 12 := by decide +kernel
theorem cell5_1152 : block 5 1152 12 := by decide +kernel
theorem cell5_1164 : block 5 1164 12 := by decide +kernel
theorem cell5_1176 : block 5 1176 12 := by decide +kernel
theorem cell5_1188 : block 5 1188 12 := by decide +kernel
theorem cell5_1200 : block 5 1200 12 := by decide +kernel
theorem cell5_1212 : block 5 1212 12 := by decide +kernel
theorem cell5_1224 : block 5 1224 12 := by decide +kernel
theorem cell5_1236 : block 5 1236 12 := by decide +kernel
theorem cell5_1248 : block 5 1248 12 := by decide +kernel
theorem cell5_1260 : block 5 1260 12 := by decide +kernel
theorem cell5_1272 : block 5 1272 12 := by decide +kernel
theorem cell5_1284 : block 5 1284 12 := by decide +kernel

theorem Row5At1140 : block 5 1140 156 :=
  (merge (r:=5) (i:=1140) (m:=12) (n:=144) cell5_1140
      (merge (r:=5) (i:=1152) (m:=12) (n:=132) cell5_1152
      (merge (r:=5) (i:=1164) (m:=12) (n:=120) cell5_1164
      (merge (r:=5) (i:=1176) (m:=12) (n:=108) cell5_1176
      (merge (r:=5) (i:=1188) (m:=12) (n:=96) cell5_1188
      (merge (r:=5) (i:=1200) (m:=12) (n:=84) cell5_1200
      (merge (r:=5) (i:=1212) (m:=12) (n:=72) cell5_1212
      (merge (r:=5) (i:=1224) (m:=12) (n:=60) cell5_1224
      (merge (r:=5) (i:=1236) (m:=12) (n:=48) cell5_1236
      (merge (r:=5) (i:=1248) (m:=12) (n:=36) cell5_1248
      (merge (r:=5) (i:=1260) (m:=12) (n:=24) cell5_1260
      (merge (r:=5) (i:=1272) (m:=12) (n:=12) cell5_1272
      cell5_1284))))))))))))
#print axioms Row5At1140
end CollatzLocal.AnchorRaw
end
