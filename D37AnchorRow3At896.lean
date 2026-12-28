module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell3_896 : block 3 896 12 := by decide +kernel
theorem cell3_908 : block 3 908 12 := by decide +kernel
theorem cell3_920 : block 3 920 12 := by decide +kernel
theorem cell3_932 : block 3 932 12 := by decide +kernel
theorem cell3_944 : block 3 944 12 := by decide +kernel
theorem cell3_956 : block 3 956 12 := by decide +kernel
theorem cell3_968 : block 3 968 12 := by decide +kernel
theorem cell3_980 : block 3 980 12 := by decide +kernel
theorem cell3_992 : block 3 992 12 := by decide +kernel
theorem cell3_1004 : block 3 1004 12 := by decide +kernel
theorem cell3_1016 : block 3 1016 12 := by decide +kernel
theorem cell3_1028 : block 3 1028 12 := by decide +kernel
theorem cell3_1040 : block 3 1040 12 := by decide +kernel

theorem Row3At896 : block 3 896 156 :=
  (merge (r:=3) (i:=896) (m:=12) (n:=144) cell3_896
      (merge (r:=3) (i:=908) (m:=12) (n:=132) cell3_908
      (merge (r:=3) (i:=920) (m:=12) (n:=120) cell3_920
      (merge (r:=3) (i:=932) (m:=12) (n:=108) cell3_932
      (merge (r:=3) (i:=944) (m:=12) (n:=96) cell3_944
      (merge (r:=3) (i:=956) (m:=12) (n:=84) cell3_956
      (merge (r:=3) (i:=968) (m:=12) (n:=72) cell3_968
      (merge (r:=3) (i:=980) (m:=12) (n:=60) cell3_980
      (merge (r:=3) (i:=992) (m:=12) (n:=48) cell3_992
      (merge (r:=3) (i:=1004) (m:=12) (n:=36) cell3_1004
      (merge (r:=3) (i:=1016) (m:=12) (n:=24) cell3_1016
      (merge (r:=3) (i:=1028) (m:=12) (n:=12) cell3_1028
      cell3_1040))))))))))))
#print axioms Row3At896
end CollatzLocal.AnchorRaw
end
