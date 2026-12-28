module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell0_921 : block 0 921 12 := by decide +kernel
theorem cell0_933 : block 0 933 12 := by decide +kernel
theorem cell0_945 : block 0 945 12 := by decide +kernel
theorem cell0_957 : block 0 957 12 := by decide +kernel
theorem cell0_969 : block 0 969 12 := by decide +kernel
theorem cell0_981 : block 0 981 12 := by decide +kernel
theorem cell0_993 : block 0 993 12 := by decide +kernel
theorem cell0_1005 : block 0 1005 12 := by decide +kernel
theorem cell0_1017 : block 0 1017 12 := by decide +kernel
theorem cell0_1029 : block 0 1029 12 := by decide +kernel
theorem cell0_1041 : block 0 1041 12 := by decide +kernel
theorem cell0_1053 : block 0 1053 12 := by decide +kernel
theorem cell0_1065 : block 0 1065 12 := by decide +kernel

theorem Row0At921 : block 0 921 156 :=
  (merge (r:=0) (i:=921) (m:=12) (n:=144) cell0_921
      (merge (r:=0) (i:=933) (m:=12) (n:=132) cell0_933
      (merge (r:=0) (i:=945) (m:=12) (n:=120) cell0_945
      (merge (r:=0) (i:=957) (m:=12) (n:=108) cell0_957
      (merge (r:=0) (i:=969) (m:=12) (n:=96) cell0_969
      (merge (r:=0) (i:=981) (m:=12) (n:=84) cell0_981
      (merge (r:=0) (i:=993) (m:=12) (n:=72) cell0_993
      (merge (r:=0) (i:=1005) (m:=12) (n:=60) cell0_1005
      (merge (r:=0) (i:=1017) (m:=12) (n:=48) cell0_1017
      (merge (r:=0) (i:=1029) (m:=12) (n:=36) cell0_1029
      (merge (r:=0) (i:=1041) (m:=12) (n:=24) cell0_1041
      (merge (r:=0) (i:=1053) (m:=12) (n:=12) cell0_1053
      cell0_1065))))))))))))
#print axioms Row0At921
end CollatzLocal.AnchorRaw
end
