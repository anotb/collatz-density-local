module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell0_609 : block 0 609 12 := by decide +kernel
theorem cell0_621 : block 0 621 12 := by decide +kernel
theorem cell0_633 : block 0 633 12 := by decide +kernel
theorem cell0_645 : block 0 645 12 := by decide +kernel
theorem cell0_657 : block 0 657 12 := by decide +kernel
theorem cell0_669 : block 0 669 12 := by decide +kernel
theorem cell0_681 : block 0 681 12 := by decide +kernel
theorem cell0_693 : block 0 693 12 := by decide +kernel
theorem cell0_705 : block 0 705 12 := by decide +kernel
theorem cell0_717 : block 0 717 12 := by decide +kernel
theorem cell0_729 : block 0 729 12 := by decide +kernel
theorem cell0_741 : block 0 741 12 := by decide +kernel
theorem cell0_753 : block 0 753 12 := by decide +kernel

theorem Row0At609 : block 0 609 156 :=
  (merge (r:=0) (i:=609) (m:=12) (n:=144) cell0_609
      (merge (r:=0) (i:=621) (m:=12) (n:=132) cell0_621
      (merge (r:=0) (i:=633) (m:=12) (n:=120) cell0_633
      (merge (r:=0) (i:=645) (m:=12) (n:=108) cell0_645
      (merge (r:=0) (i:=657) (m:=12) (n:=96) cell0_657
      (merge (r:=0) (i:=669) (m:=12) (n:=84) cell0_669
      (merge (r:=0) (i:=681) (m:=12) (n:=72) cell0_681
      (merge (r:=0) (i:=693) (m:=12) (n:=60) cell0_693
      (merge (r:=0) (i:=705) (m:=12) (n:=48) cell0_705
      (merge (r:=0) (i:=717) (m:=12) (n:=36) cell0_717
      (merge (r:=0) (i:=729) (m:=12) (n:=24) cell0_729
      (merge (r:=0) (i:=741) (m:=12) (n:=12) cell0_741
      cell0_753))))))))))))
#print axioms Row0At609
end CollatzLocal.AnchorRaw
end
