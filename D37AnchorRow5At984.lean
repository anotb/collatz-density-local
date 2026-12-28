module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell5_984 : block 5 984 12 := by decide +kernel
theorem cell5_996 : block 5 996 12 := by decide +kernel
theorem cell5_1008 : block 5 1008 12 := by decide +kernel
theorem cell5_1020 : block 5 1020 12 := by decide +kernel
theorem cell5_1032 : block 5 1032 12 := by decide +kernel
theorem cell5_1044 : block 5 1044 12 := by decide +kernel
theorem cell5_1056 : block 5 1056 12 := by decide +kernel
theorem cell5_1068 : block 5 1068 12 := by decide +kernel
theorem cell5_1080 : block 5 1080 12 := by decide +kernel
theorem cell5_1092 : block 5 1092 12 := by decide +kernel
theorem cell5_1104 : block 5 1104 12 := by decide +kernel
theorem cell5_1116 : block 5 1116 12 := by decide +kernel
theorem cell5_1128 : block 5 1128 12 := by decide +kernel

theorem Row5At984 : block 5 984 156 :=
  (merge (r:=5) (i:=984) (m:=12) (n:=144) cell5_984
      (merge (r:=5) (i:=996) (m:=12) (n:=132) cell5_996
      (merge (r:=5) (i:=1008) (m:=12) (n:=120) cell5_1008
      (merge (r:=5) (i:=1020) (m:=12) (n:=108) cell5_1020
      (merge (r:=5) (i:=1032) (m:=12) (n:=96) cell5_1032
      (merge (r:=5) (i:=1044) (m:=12) (n:=84) cell5_1044
      (merge (r:=5) (i:=1056) (m:=12) (n:=72) cell5_1056
      (merge (r:=5) (i:=1068) (m:=12) (n:=60) cell5_1068
      (merge (r:=5) (i:=1080) (m:=12) (n:=48) cell5_1080
      (merge (r:=5) (i:=1092) (m:=12) (n:=36) cell5_1092
      (merge (r:=5) (i:=1104) (m:=12) (n:=24) cell5_1104
      (merge (r:=5) (i:=1116) (m:=12) (n:=12) cell5_1116
      cell5_1128))))))))))))
#print axioms Row5At984
end CollatzLocal.AnchorRaw
end
