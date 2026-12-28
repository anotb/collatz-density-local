module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell5_828 : block 5 828 12 := by decide +kernel
theorem cell5_840 : block 5 840 12 := by decide +kernel
theorem cell5_852 : block 5 852 12 := by decide +kernel
theorem cell5_864 : block 5 864 12 := by decide +kernel
theorem cell5_876 : block 5 876 12 := by decide +kernel
theorem cell5_888 : block 5 888 12 := by decide +kernel
theorem cell5_900 : block 5 900 12 := by decide +kernel
theorem cell5_912 : block 5 912 12 := by decide +kernel
theorem cell5_924 : block 5 924 12 := by decide +kernel
theorem cell5_936 : block 5 936 12 := by decide +kernel
theorem cell5_948 : block 5 948 12 := by decide +kernel
theorem cell5_960 : block 5 960 12 := by decide +kernel
theorem cell5_972 : block 5 972 12 := by decide +kernel

theorem Row5At828 : block 5 828 156 :=
  (merge (r:=5) (i:=828) (m:=12) (n:=144) cell5_828
      (merge (r:=5) (i:=840) (m:=12) (n:=132) cell5_840
      (merge (r:=5) (i:=852) (m:=12) (n:=120) cell5_852
      (merge (r:=5) (i:=864) (m:=12) (n:=108) cell5_864
      (merge (r:=5) (i:=876) (m:=12) (n:=96) cell5_876
      (merge (r:=5) (i:=888) (m:=12) (n:=84) cell5_888
      (merge (r:=5) (i:=900) (m:=12) (n:=72) cell5_900
      (merge (r:=5) (i:=912) (m:=12) (n:=60) cell5_912
      (merge (r:=5) (i:=924) (m:=12) (n:=48) cell5_924
      (merge (r:=5) (i:=936) (m:=12) (n:=36) cell5_936
      (merge (r:=5) (i:=948) (m:=12) (n:=24) cell5_948
      (merge (r:=5) (i:=960) (m:=12) (n:=12) cell5_960
      cell5_972))))))))))))
#print axioms Row5At828
end CollatzLocal.AnchorRaw
end
