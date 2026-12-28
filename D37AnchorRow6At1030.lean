module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell6_1030 : block 6 1030 12 := by decide +kernel
theorem cell6_1042 : block 6 1042 12 := by decide +kernel
theorem cell6_1054 : block 6 1054 12 := by decide +kernel
theorem cell6_1066 : block 6 1066 12 := by decide +kernel
theorem cell6_1078 : block 6 1078 12 := by decide +kernel
theorem cell6_1090 : block 6 1090 12 := by decide +kernel
theorem cell6_1102 : block 6 1102 12 := by decide +kernel
theorem cell6_1114 : block 6 1114 12 := by decide +kernel
theorem cell6_1126 : block 6 1126 12 := by decide +kernel
theorem cell6_1138 : block 6 1138 12 := by decide +kernel
theorem cell6_1150 : block 6 1150 12 := by decide +kernel
theorem cell6_1162 : block 6 1162 12 := by decide +kernel
theorem cell6_1174 : block 6 1174 12 := by decide +kernel

theorem Row6At1030 : block 6 1030 156 :=
  (merge (r:=6) (i:=1030) (m:=12) (n:=144) cell6_1030
      (merge (r:=6) (i:=1042) (m:=12) (n:=132) cell6_1042
      (merge (r:=6) (i:=1054) (m:=12) (n:=120) cell6_1054
      (merge (r:=6) (i:=1066) (m:=12) (n:=108) cell6_1066
      (merge (r:=6) (i:=1078) (m:=12) (n:=96) cell6_1078
      (merge (r:=6) (i:=1090) (m:=12) (n:=84) cell6_1090
      (merge (r:=6) (i:=1102) (m:=12) (n:=72) cell6_1102
      (merge (r:=6) (i:=1114) (m:=12) (n:=60) cell6_1114
      (merge (r:=6) (i:=1126) (m:=12) (n:=48) cell6_1126
      (merge (r:=6) (i:=1138) (m:=12) (n:=36) cell6_1138
      (merge (r:=6) (i:=1150) (m:=12) (n:=24) cell6_1150
      (merge (r:=6) (i:=1162) (m:=12) (n:=12) cell6_1162
      cell6_1174))))))))))))
#print axioms Row6At1030
end CollatzLocal.AnchorRaw
end
