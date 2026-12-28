module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell0_765 : block 0 765 12 := by decide +kernel
theorem cell0_777 : block 0 777 12 := by decide +kernel
theorem cell0_789 : block 0 789 12 := by decide +kernel
theorem cell0_801 : block 0 801 12 := by decide +kernel
theorem cell0_813 : block 0 813 12 := by decide +kernel
theorem cell0_825 : block 0 825 12 := by decide +kernel
theorem cell0_837 : block 0 837 12 := by decide +kernel
theorem cell0_849 : block 0 849 12 := by decide +kernel
theorem cell0_861 : block 0 861 12 := by decide +kernel
theorem cell0_873 : block 0 873 12 := by decide +kernel
theorem cell0_885 : block 0 885 12 := by decide +kernel
theorem cell0_897 : block 0 897 12 := by decide +kernel
theorem cell0_909 : block 0 909 12 := by decide +kernel

theorem Row0At765 : block 0 765 156 :=
  (merge (r:=0) (i:=765) (m:=12) (n:=144) cell0_765
      (merge (r:=0) (i:=777) (m:=12) (n:=132) cell0_777
      (merge (r:=0) (i:=789) (m:=12) (n:=120) cell0_789
      (merge (r:=0) (i:=801) (m:=12) (n:=108) cell0_801
      (merge (r:=0) (i:=813) (m:=12) (n:=96) cell0_813
      (merge (r:=0) (i:=825) (m:=12) (n:=84) cell0_825
      (merge (r:=0) (i:=837) (m:=12) (n:=72) cell0_837
      (merge (r:=0) (i:=849) (m:=12) (n:=60) cell0_849
      (merge (r:=0) (i:=861) (m:=12) (n:=48) cell0_861
      (merge (r:=0) (i:=873) (m:=12) (n:=36) cell0_873
      (merge (r:=0) (i:=885) (m:=12) (n:=24) cell0_885
      (merge (r:=0) (i:=897) (m:=12) (n:=12) cell0_897
      cell0_909))))))))))))
#print axioms Row0At765
end CollatzLocal.AnchorRaw
end
