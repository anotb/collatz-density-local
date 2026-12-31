module
public import D37DeltaBloomSet10Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q10Page5040At6563 : Lite.pack q10.test 6563 18 = true := by decide +kernel
theorem q10Page5040At6581 : Lite.pack q10.test 6581 18 = true := by decide +kernel
theorem q10Page5040At6599 : Lite.pack q10.test 6599 18 = true := by decide +kernel
theorem q10Page5040At6617 : Lite.pack q10.test 6617 18 = true := by decide +kernel
theorem q10Page5040At6635 : Lite.pack q10.test 6635 18 = true := by decide +kernel
theorem q10Page5040At6653 : Lite.pack q10.test 6653 18 = true := by decide +kernel
theorem q10Page5040At6671 : Lite.pack q10.test 6671 18 = true := by decide +kernel
theorem q10Page5040At6689 : Lite.pack q10.test 6689 18 = true := by decide +kernel
theorem q10Page5040At6707 : Lite.pack q10.test 6707 18 = true := by decide +kernel
theorem q10Page5040At6725 : Lite.pack q10.test 6725 18 = true := by decide +kernel
theorem q10Page5040At6743 : Lite.pack q10.test 6743 18 = true := by decide +kernel
theorem q10Page5040At6761 : Lite.pack q10.test 6761 18 = true := by decide +kernel
theorem q10Page5040At6779 : Lite.pack q10.test 6779 18 = true := by decide +kernel
theorem q10Page5040At6797 : Lite.pack q10.test 6797 18 = true := by decide +kernel
theorem q10Page5040At6815 : Lite.pack q10.test 6815 18 = true := by decide +kernel
theorem q10Page5040At6833 : Lite.pack q10.test 6833 18 = true := by decide +kernel
theorem q10Page5040At6851 : Lite.pack q10.test 6851 18 = true := by decide +kernel
theorem q10Page5040At6869 : Lite.pack q10.test 6869 18 = true := by decide +kernel
theorem q10Page5040At6887 : Lite.pack q10.test 6887 18 = true := by decide +kernel
theorem q10Page5040At6905 : Lite.pack q10.test 6905 18 = true := by decide +kernel
theorem q10Page5040At6923 : Lite.pack q10.test 6923 7 = true := by decide +kernel

theorem q10Page5040 : Lite.pack q10.test 6563 367 = true :=
  (Ladder.pair (f:=q10.test) (a:=6563) (b:=6851) (n:=288) (m:=79) rfl (Ladder.pair (f:=q10.test) (a:=6563) (b:=6707) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=6563) (b:=6635) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=6563) (b:=6599) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6563) (b:=6581) (n:=18) (m:=18) rfl q10Page5040At6563 q10Page5040At6581) (Ladder.pair (f:=q10.test) (a:=6599) (b:=6617) (n:=18) (m:=18) rfl q10Page5040At6599 q10Page5040At6617)) (Ladder.pair (f:=q10.test) (a:=6635) (b:=6671) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6635) (b:=6653) (n:=18) (m:=18) rfl q10Page5040At6635 q10Page5040At6653) (Ladder.pair (f:=q10.test) (a:=6671) (b:=6689) (n:=18) (m:=18) rfl q10Page5040At6671 q10Page5040At6689))) (Ladder.pair (f:=q10.test) (a:=6707) (b:=6779) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=6707) (b:=6743) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6707) (b:=6725) (n:=18) (m:=18) rfl q10Page5040At6707 q10Page5040At6725) (Ladder.pair (f:=q10.test) (a:=6743) (b:=6761) (n:=18) (m:=18) rfl q10Page5040At6743 q10Page5040At6761)) (Ladder.pair (f:=q10.test) (a:=6779) (b:=6815) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6779) (b:=6797) (n:=18) (m:=18) rfl q10Page5040At6779 q10Page5040At6797) (Ladder.pair (f:=q10.test) (a:=6815) (b:=6833) (n:=18) (m:=18) rfl q10Page5040At6815 q10Page5040At6833)))) (Ladder.pair (f:=q10.test) (a:=6851) (b:=6923) (n:=72) (m:=7) rfl (Ladder.pair (f:=q10.test) (a:=6851) (b:=6887) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=6851) (b:=6869) (n:=18) (m:=18) rfl q10Page5040At6851 q10Page5040At6869) (Ladder.pair (f:=q10.test) (a:=6887) (b:=6905) (n:=18) (m:=18) rfl q10Page5040At6887 q10Page5040At6905)) q10Page5040At6923))

#print axioms q10Page5040

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
