module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell4_939 : block 4 939 12 := by decide +kernel
theorem cell4_951 : block 4 951 12 := by decide +kernel
theorem cell4_963 : block 4 963 12 := by decide +kernel
theorem cell4_975 : block 4 975 12 := by decide +kernel
theorem cell4_987 : block 4 987 12 := by decide +kernel
theorem cell4_999 : block 4 999 12 := by decide +kernel
theorem cell4_1011 : block 4 1011 12 := by decide +kernel
theorem cell4_1023 : block 4 1023 12 := by decide +kernel
theorem cell4_1035 : block 4 1035 12 := by decide +kernel
theorem cell4_1047 : block 4 1047 12 := by decide +kernel
theorem cell4_1059 : block 4 1059 12 := by decide +kernel
theorem cell4_1071 : block 4 1071 12 := by decide +kernel
theorem cell4_1083 : block 4 1083 12 := by decide +kernel

theorem Row4At939 : block 4 939 156 :=
  (merge (r:=4) (i:=939) (m:=12) (n:=144) cell4_939
      (merge (r:=4) (i:=951) (m:=12) (n:=132) cell4_951
      (merge (r:=4) (i:=963) (m:=12) (n:=120) cell4_963
      (merge (r:=4) (i:=975) (m:=12) (n:=108) cell4_975
      (merge (r:=4) (i:=987) (m:=12) (n:=96) cell4_987
      (merge (r:=4) (i:=999) (m:=12) (n:=84) cell4_999
      (merge (r:=4) (i:=1011) (m:=12) (n:=72) cell4_1011
      (merge (r:=4) (i:=1023) (m:=12) (n:=60) cell4_1023
      (merge (r:=4) (i:=1035) (m:=12) (n:=48) cell4_1035
      (merge (r:=4) (i:=1047) (m:=12) (n:=36) cell4_1047
      (merge (r:=4) (i:=1059) (m:=12) (n:=24) cell4_1059
      (merge (r:=4) (i:=1071) (m:=12) (n:=12) cell4_1071
      cell4_1083))))))))))))
#print axioms Row4At939
end CollatzLocal.AnchorRaw
end
