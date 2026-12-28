module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell1_650 : block 1 650 12 := by decide +kernel
theorem cell1_662 : block 1 662 12 := by decide +kernel
theorem cell1_674 : block 1 674 12 := by decide +kernel
theorem cell1_686 : block 1 686 12 := by decide +kernel
theorem cell1_698 : block 1 698 12 := by decide +kernel
theorem cell1_710 : block 1 710 12 := by decide +kernel
theorem cell1_722 : block 1 722 12 := by decide +kernel
theorem cell1_734 : block 1 734 12 := by decide +kernel
theorem cell1_746 : block 1 746 12 := by decide +kernel
theorem cell1_758 : block 1 758 12 := by decide +kernel
theorem cell1_770 : block 1 770 12 := by decide +kernel
theorem cell1_782 : block 1 782 12 := by decide +kernel
theorem cell1_794 : block 1 794 12 := by decide +kernel

theorem Row1At650 : block 1 650 156 :=
  (merge (r:=1) (i:=650) (m:=12) (n:=144) cell1_650
      (merge (r:=1) (i:=662) (m:=12) (n:=132) cell1_662
      (merge (r:=1) (i:=674) (m:=12) (n:=120) cell1_674
      (merge (r:=1) (i:=686) (m:=12) (n:=108) cell1_686
      (merge (r:=1) (i:=698) (m:=12) (n:=96) cell1_698
      (merge (r:=1) (i:=710) (m:=12) (n:=84) cell1_710
      (merge (r:=1) (i:=722) (m:=12) (n:=72) cell1_722
      (merge (r:=1) (i:=734) (m:=12) (n:=60) cell1_734
      (merge (r:=1) (i:=746) (m:=12) (n:=48) cell1_746
      (merge (r:=1) (i:=758) (m:=12) (n:=36) cell1_758
      (merge (r:=1) (i:=770) (m:=12) (n:=24) cell1_770
      (merge (r:=1) (i:=782) (m:=12) (n:=12) cell1_782
      cell1_794))))))))))))
#print axioms Row1At650
end CollatzLocal.AnchorRaw
end
