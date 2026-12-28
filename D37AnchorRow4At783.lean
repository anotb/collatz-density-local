module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell4_783 : block 4 783 12 := by decide +kernel
theorem cell4_795 : block 4 795 12 := by decide +kernel
theorem cell4_807 : block 4 807 12 := by decide +kernel
theorem cell4_819 : block 4 819 12 := by decide +kernel
theorem cell4_831 : block 4 831 12 := by decide +kernel
theorem cell4_843 : block 4 843 12 := by decide +kernel
theorem cell4_855 : block 4 855 12 := by decide +kernel
theorem cell4_867 : block 4 867 12 := by decide +kernel
theorem cell4_879 : block 4 879 12 := by decide +kernel
theorem cell4_891 : block 4 891 12 := by decide +kernel
theorem cell4_903 : block 4 903 12 := by decide +kernel
theorem cell4_915 : block 4 915 12 := by decide +kernel
theorem cell4_927 : block 4 927 12 := by decide +kernel

theorem Row4At783 : block 4 783 156 :=
  (merge (r:=4) (i:=783) (m:=12) (n:=144) cell4_783
      (merge (r:=4) (i:=795) (m:=12) (n:=132) cell4_795
      (merge (r:=4) (i:=807) (m:=12) (n:=120) cell4_807
      (merge (r:=4) (i:=819) (m:=12) (n:=108) cell4_819
      (merge (r:=4) (i:=831) (m:=12) (n:=96) cell4_831
      (merge (r:=4) (i:=843) (m:=12) (n:=84) cell4_843
      (merge (r:=4) (i:=855) (m:=12) (n:=72) cell4_855
      (merge (r:=4) (i:=867) (m:=12) (n:=60) cell4_867
      (merge (r:=4) (i:=879) (m:=12) (n:=48) cell4_879
      (merge (r:=4) (i:=891) (m:=12) (n:=36) cell4_891
      (merge (r:=4) (i:=903) (m:=12) (n:=24) cell4_903
      (merge (r:=4) (i:=915) (m:=12) (n:=12) cell4_915
      cell4_927))))))))))))
#print axioms Row4At783
end CollatzLocal.AnchorRaw
end
