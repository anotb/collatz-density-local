module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell3_740 : block 3 740 12 := by decide +kernel
theorem cell3_752 : block 3 752 12 := by decide +kernel
theorem cell3_764 : block 3 764 12 := by decide +kernel
theorem cell3_776 : block 3 776 12 := by decide +kernel
theorem cell3_788 : block 3 788 12 := by decide +kernel
theorem cell3_800 : block 3 800 12 := by decide +kernel
theorem cell3_812 : block 3 812 12 := by decide +kernel
theorem cell3_824 : block 3 824 12 := by decide +kernel
theorem cell3_836 : block 3 836 12 := by decide +kernel
theorem cell3_848 : block 3 848 12 := by decide +kernel
theorem cell3_860 : block 3 860 12 := by decide +kernel
theorem cell3_872 : block 3 872 12 := by decide +kernel
theorem cell3_884 : block 3 884 12 := by decide +kernel

theorem Row3At740 : block 3 740 156 :=
  (merge (r:=3) (i:=740) (m:=12) (n:=144) cell3_740
      (merge (r:=3) (i:=752) (m:=12) (n:=132) cell3_752
      (merge (r:=3) (i:=764) (m:=12) (n:=120) cell3_764
      (merge (r:=3) (i:=776) (m:=12) (n:=108) cell3_776
      (merge (r:=3) (i:=788) (m:=12) (n:=96) cell3_788
      (merge (r:=3) (i:=800) (m:=12) (n:=84) cell3_800
      (merge (r:=3) (i:=812) (m:=12) (n:=72) cell3_812
      (merge (r:=3) (i:=824) (m:=12) (n:=60) cell3_824
      (merge (r:=3) (i:=836) (m:=12) (n:=48) cell3_836
      (merge (r:=3) (i:=848) (m:=12) (n:=36) cell3_848
      (merge (r:=3) (i:=860) (m:=12) (n:=24) cell3_860
      (merge (r:=3) (i:=872) (m:=12) (n:=12) cell3_872
      cell3_884))))))))))))
#print axioms Row3At740
end CollatzLocal.AnchorRaw
end
