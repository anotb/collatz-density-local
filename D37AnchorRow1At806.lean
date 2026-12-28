module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell1_806 : block 1 806 12 := by decide +kernel
theorem cell1_818 : block 1 818 12 := by decide +kernel
theorem cell1_830 : block 1 830 12 := by decide +kernel
theorem cell1_842 : block 1 842 12 := by decide +kernel
theorem cell1_854 : block 1 854 12 := by decide +kernel
theorem cell1_866 : block 1 866 12 := by decide +kernel
theorem cell1_878 : block 1 878 12 := by decide +kernel
theorem cell1_890 : block 1 890 12 := by decide +kernel
theorem cell1_902 : block 1 902 12 := by decide +kernel
theorem cell1_914 : block 1 914 12 := by decide +kernel
theorem cell1_926 : block 1 926 12 := by decide +kernel
theorem cell1_938 : block 1 938 12 := by decide +kernel
theorem cell1_950 : block 1 950 12 := by decide +kernel

theorem Row1At806 : block 1 806 156 :=
  (merge (r:=1) (i:=806) (m:=12) (n:=144) cell1_806
      (merge (r:=1) (i:=818) (m:=12) (n:=132) cell1_818
      (merge (r:=1) (i:=830) (m:=12) (n:=120) cell1_830
      (merge (r:=1) (i:=842) (m:=12) (n:=108) cell1_842
      (merge (r:=1) (i:=854) (m:=12) (n:=96) cell1_854
      (merge (r:=1) (i:=866) (m:=12) (n:=84) cell1_866
      (merge (r:=1) (i:=878) (m:=12) (n:=72) cell1_878
      (merge (r:=1) (i:=890) (m:=12) (n:=60) cell1_890
      (merge (r:=1) (i:=902) (m:=12) (n:=48) cell1_902
      (merge (r:=1) (i:=914) (m:=12) (n:=36) cell1_914
      (merge (r:=1) (i:=926) (m:=12) (n:=24) cell1_926
      (merge (r:=1) (i:=938) (m:=12) (n:=12) cell1_938
      cell1_950))))))))))))
#print axioms Row1At806
end CollatzLocal.AnchorRaw
end
