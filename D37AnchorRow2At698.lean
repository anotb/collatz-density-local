module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell2_698 : block 2 698 12 := by decide +kernel
theorem cell2_710 : block 2 710 12 := by decide +kernel
theorem cell2_722 : block 2 722 12 := by decide +kernel
theorem cell2_734 : block 2 734 12 := by decide +kernel
theorem cell2_746 : block 2 746 12 := by decide +kernel
theorem cell2_758 : block 2 758 12 := by decide +kernel
theorem cell2_770 : block 2 770 12 := by decide +kernel
theorem cell2_782 : block 2 782 12 := by decide +kernel
theorem cell2_794 : block 2 794 12 := by decide +kernel
theorem cell2_806 : block 2 806 12 := by decide +kernel
theorem cell2_818 : block 2 818 12 := by decide +kernel
theorem cell2_830 : block 2 830 12 := by decide +kernel
theorem cell2_842 : block 2 842 12 := by decide +kernel

theorem Row2At698 : block 2 698 156 :=
  (merge (r:=2) (i:=698) (m:=12) (n:=144) cell2_698
      (merge (r:=2) (i:=710) (m:=12) (n:=132) cell2_710
      (merge (r:=2) (i:=722) (m:=12) (n:=120) cell2_722
      (merge (r:=2) (i:=734) (m:=12) (n:=108) cell2_734
      (merge (r:=2) (i:=746) (m:=12) (n:=96) cell2_746
      (merge (r:=2) (i:=758) (m:=12) (n:=84) cell2_758
      (merge (r:=2) (i:=770) (m:=12) (n:=72) cell2_770
      (merge (r:=2) (i:=782) (m:=12) (n:=60) cell2_782
      (merge (r:=2) (i:=794) (m:=12) (n:=48) cell2_794
      (merge (r:=2) (i:=806) (m:=12) (n:=36) cell2_806
      (merge (r:=2) (i:=818) (m:=12) (n:=24) cell2_818
      (merge (r:=2) (i:=830) (m:=12) (n:=12) cell2_830
      cell2_842))))))))))))
#print axioms Row2At698
end CollatzLocal.AnchorRaw
end
