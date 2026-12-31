module
public import D37DeltaBloomSet12Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q12Page5040At6473 : Lite.pack q12.test 6473 18 = true := by decide +kernel
theorem q12Page5040At6491 : Lite.pack q12.test 6491 18 = true := by decide +kernel
theorem q12Page5040At6509 : Lite.pack q12.test 6509 18 = true := by decide +kernel
theorem q12Page5040At6527 : Lite.pack q12.test 6527 18 = true := by decide +kernel
theorem q12Page5040At6545 : Lite.pack q12.test 6545 18 = true := by decide +kernel
theorem q12Page5040At6563 : Lite.pack q12.test 6563 18 = true := by decide +kernel
theorem q12Page5040At6581 : Lite.pack q12.test 6581 18 = true := by decide +kernel
theorem q12Page5040At6599 : Lite.pack q12.test 6599 18 = true := by decide +kernel
theorem q12Page5040At6617 : Lite.pack q12.test 6617 18 = true := by decide +kernel
theorem q12Page5040At6635 : Lite.pack q12.test 6635 18 = true := by decide +kernel
theorem q12Page5040At6653 : Lite.pack q12.test 6653 18 = true := by decide +kernel
theorem q12Page5040At6671 : Lite.pack q12.test 6671 18 = true := by decide +kernel
theorem q12Page5040At6689 : Lite.pack q12.test 6689 18 = true := by decide +kernel
theorem q12Page5040At6707 : Lite.pack q12.test 6707 18 = true := by decide +kernel
theorem q12Page5040At6725 : Lite.pack q12.test 6725 18 = true := by decide +kernel
theorem q12Page5040At6743 : Lite.pack q12.test 6743 18 = true := by decide +kernel
theorem q12Page5040At6761 : Lite.pack q12.test 6761 18 = true := by decide +kernel
theorem q12Page5040At6779 : Lite.pack q12.test 6779 18 = true := by decide +kernel
theorem q12Page5040At6797 : Lite.pack q12.test 6797 18 = true := by decide +kernel
theorem q12Page5040At6815 : Lite.pack q12.test 6815 18 = true := by decide +kernel
theorem q12Page5040At6833 : Lite.pack q12.test 6833 18 = true := by decide +kernel
theorem q12Page5040At6851 : Lite.pack q12.test 6851 18 = true := by decide +kernel
theorem q12Page5040At6869 : Lite.pack q12.test 6869 18 = true := by decide +kernel
theorem q12Page5040At6887 : Lite.pack q12.test 6887 18 = true := by decide +kernel
theorem q12Page5040At6905 : Lite.pack q12.test 6905 18 = true := by decide +kernel
theorem q12Page5040At6923 : Lite.pack q12.test 6923 18 = true := by decide +kernel
theorem q12Page5040At6941 : Lite.pack q12.test 6941 18 = true := by decide +kernel
theorem q12Page5040At6959 : Lite.pack q12.test 6959 18 = true := by decide +kernel
theorem q12Page5040At6977 : Lite.pack q12.test 6977 6 = true := by decide +kernel

theorem q12Page5040 : Lite.pack q12.test 6473 510 = true :=
  (Ladder.pair (f:=q12.test) (a:=6473) (b:=6761) (n:=288) (m:=222) rfl (Ladder.pair (f:=q12.test) (a:=6473) (b:=6617) (n:=144) (m:=144) rfl (Ladder.pair (f:=q12.test) (a:=6473) (b:=6545) (n:=72) (m:=72) rfl (Ladder.pair (f:=q12.test) (a:=6473) (b:=6509) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=6473) (b:=6491) (n:=18) (m:=18) rfl q12Page5040At6473 q12Page5040At6491) (Ladder.pair (f:=q12.test) (a:=6509) (b:=6527) (n:=18) (m:=18) rfl q12Page5040At6509 q12Page5040At6527)) (Ladder.pair (f:=q12.test) (a:=6545) (b:=6581) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=6545) (b:=6563) (n:=18) (m:=18) rfl q12Page5040At6545 q12Page5040At6563) (Ladder.pair (f:=q12.test) (a:=6581) (b:=6599) (n:=18) (m:=18) rfl q12Page5040At6581 q12Page5040At6599))) (Ladder.pair (f:=q12.test) (a:=6617) (b:=6689) (n:=72) (m:=72) rfl (Ladder.pair (f:=q12.test) (a:=6617) (b:=6653) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=6617) (b:=6635) (n:=18) (m:=18) rfl q12Page5040At6617 q12Page5040At6635) (Ladder.pair (f:=q12.test) (a:=6653) (b:=6671) (n:=18) (m:=18) rfl q12Page5040At6653 q12Page5040At6671)) (Ladder.pair (f:=q12.test) (a:=6689) (b:=6725) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=6689) (b:=6707) (n:=18) (m:=18) rfl q12Page5040At6689 q12Page5040At6707) (Ladder.pair (f:=q12.test) (a:=6725) (b:=6743) (n:=18) (m:=18) rfl q12Page5040At6725 q12Page5040At6743)))) (Ladder.pair (f:=q12.test) (a:=6761) (b:=6905) (n:=144) (m:=78) rfl (Ladder.pair (f:=q12.test) (a:=6761) (b:=6833) (n:=72) (m:=72) rfl (Ladder.pair (f:=q12.test) (a:=6761) (b:=6797) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=6761) (b:=6779) (n:=18) (m:=18) rfl q12Page5040At6761 q12Page5040At6779) (Ladder.pair (f:=q12.test) (a:=6797) (b:=6815) (n:=18) (m:=18) rfl q12Page5040At6797 q12Page5040At6815)) (Ladder.pair (f:=q12.test) (a:=6833) (b:=6869) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=6833) (b:=6851) (n:=18) (m:=18) rfl q12Page5040At6833 q12Page5040At6851) (Ladder.pair (f:=q12.test) (a:=6869) (b:=6887) (n:=18) (m:=18) rfl q12Page5040At6869 q12Page5040At6887))) (Ladder.pair (f:=q12.test) (a:=6905) (b:=6977) (n:=72) (m:=6) rfl (Ladder.pair (f:=q12.test) (a:=6905) (b:=6941) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=6905) (b:=6923) (n:=18) (m:=18) rfl q12Page5040At6905 q12Page5040At6923) (Ladder.pair (f:=q12.test) (a:=6941) (b:=6959) (n:=18) (m:=18) rfl q12Page5040At6941 q12Page5040At6959)) q12Page5040At6977)))

#print axioms q12Page5040

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
