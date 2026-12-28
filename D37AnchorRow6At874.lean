module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell6_874 : block 6 874 12 := by decide +kernel
theorem cell6_886 : block 6 886 12 := by decide +kernel
theorem cell6_898 : block 6 898 12 := by decide +kernel
theorem cell6_910 : block 6 910 12 := by decide +kernel
theorem cell6_922 : block 6 922 12 := by decide +kernel
theorem cell6_934 : block 6 934 12 := by decide +kernel
theorem cell6_946 : block 6 946 12 := by decide +kernel
theorem cell6_958 : block 6 958 12 := by decide +kernel
theorem cell6_970 : block 6 970 12 := by decide +kernel
theorem cell6_982 : block 6 982 12 := by decide +kernel
theorem cell6_994 : block 6 994 12 := by decide +kernel
theorem cell6_1006 : block 6 1006 12 := by decide +kernel
theorem cell6_1018 : block 6 1018 12 := by decide +kernel

theorem Row6At874 : block 6 874 156 :=
  (merge (r:=6) (i:=874) (m:=12) (n:=144) cell6_874
      (merge (r:=6) (i:=886) (m:=12) (n:=132) cell6_886
      (merge (r:=6) (i:=898) (m:=12) (n:=120) cell6_898
      (merge (r:=6) (i:=910) (m:=12) (n:=108) cell6_910
      (merge (r:=6) (i:=922) (m:=12) (n:=96) cell6_922
      (merge (r:=6) (i:=934) (m:=12) (n:=84) cell6_934
      (merge (r:=6) (i:=946) (m:=12) (n:=72) cell6_946
      (merge (r:=6) (i:=958) (m:=12) (n:=60) cell6_958
      (merge (r:=6) (i:=970) (m:=12) (n:=48) cell6_970
      (merge (r:=6) (i:=982) (m:=12) (n:=36) cell6_982
      (merge (r:=6) (i:=994) (m:=12) (n:=24) cell6_994
      (merge (r:=6) (i:=1006) (m:=12) (n:=12) cell6_1006
      cell6_1018))))))))))))
#print axioms Row6At874
end CollatzLocal.AnchorRaw
end
