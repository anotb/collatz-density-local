module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell2_854 : block 2 854 12 := by decide +kernel
theorem cell2_866 : block 2 866 12 := by decide +kernel
theorem cell2_878 : block 2 878 12 := by decide +kernel
theorem cell2_890 : block 2 890 12 := by decide +kernel
theorem cell2_902 : block 2 902 12 := by decide +kernel
theorem cell2_914 : block 2 914 12 := by decide +kernel
theorem cell2_926 : block 2 926 12 := by decide +kernel
theorem cell2_938 : block 2 938 12 := by decide +kernel
theorem cell2_950 : block 2 950 12 := by decide +kernel
theorem cell2_962 : block 2 962 12 := by decide +kernel
theorem cell2_974 : block 2 974 12 := by decide +kernel
theorem cell2_986 : block 2 986 12 := by decide +kernel
theorem cell2_998 : block 2 998 12 := by decide +kernel

theorem Row2At854 : block 2 854 156 :=
  (merge (r:=2) (i:=854) (m:=12) (n:=144) cell2_854
      (merge (r:=2) (i:=866) (m:=12) (n:=132) cell2_866
      (merge (r:=2) (i:=878) (m:=12) (n:=120) cell2_878
      (merge (r:=2) (i:=890) (m:=12) (n:=108) cell2_890
      (merge (r:=2) (i:=902) (m:=12) (n:=96) cell2_902
      (merge (r:=2) (i:=914) (m:=12) (n:=84) cell2_914
      (merge (r:=2) (i:=926) (m:=12) (n:=72) cell2_926
      (merge (r:=2) (i:=938) (m:=12) (n:=60) cell2_938
      (merge (r:=2) (i:=950) (m:=12) (n:=48) cell2_950
      (merge (r:=2) (i:=962) (m:=12) (n:=36) cell2_962
      (merge (r:=2) (i:=974) (m:=12) (n:=24) cell2_974
      (merge (r:=2) (i:=986) (m:=12) (n:=12) cell2_986
      cell2_998))))))))))))
#print axioms Row2At854
end CollatzLocal.AnchorRaw
end
