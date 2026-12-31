module
public import D37DeltaBloomSet09Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q09Page5040At6609 : Lite.pack q09.test 6609 18 = true := by decide +kernel
theorem q09Page5040At6627 : Lite.pack q09.test 6627 18 = true := by decide +kernel
theorem q09Page5040At6645 : Lite.pack q09.test 6645 18 = true := by decide +kernel
theorem q09Page5040At6663 : Lite.pack q09.test 6663 18 = true := by decide +kernel
theorem q09Page5040At6681 : Lite.pack q09.test 6681 18 = true := by decide +kernel
theorem q09Page5040At6699 : Lite.pack q09.test 6699 18 = true := by decide +kernel
theorem q09Page5040At6717 : Lite.pack q09.test 6717 18 = true := by decide +kernel
theorem q09Page5040At6735 : Lite.pack q09.test 6735 18 = true := by decide +kernel
theorem q09Page5040At6753 : Lite.pack q09.test 6753 18 = true := by decide +kernel
theorem q09Page5040At6771 : Lite.pack q09.test 6771 18 = true := by decide +kernel
theorem q09Page5040At6789 : Lite.pack q09.test 6789 18 = true := by decide +kernel
theorem q09Page5040At6807 : Lite.pack q09.test 6807 3 = true := by decide +kernel

theorem q09Page5040 : Lite.pack q09.test 6609 201 = true :=
  (Ladder.pair (f:=q09.test) (a:=6609) (b:=6753) (n:=144) (m:=57) rfl (Ladder.pair (f:=q09.test) (a:=6609) (b:=6681) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=6609) (b:=6645) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=6609) (b:=6627) (n:=18) (m:=18) rfl q09Page5040At6609 q09Page5040At6627) (Ladder.pair (f:=q09.test) (a:=6645) (b:=6663) (n:=18) (m:=18) rfl q09Page5040At6645 q09Page5040At6663)) (Ladder.pair (f:=q09.test) (a:=6681) (b:=6717) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=6681) (b:=6699) (n:=18) (m:=18) rfl q09Page5040At6681 q09Page5040At6699) (Ladder.pair (f:=q09.test) (a:=6717) (b:=6735) (n:=18) (m:=18) rfl q09Page5040At6717 q09Page5040At6735))) (Ladder.pair (f:=q09.test) (a:=6753) (b:=6789) (n:=36) (m:=21) rfl (Ladder.pair (f:=q09.test) (a:=6753) (b:=6771) (n:=18) (m:=18) rfl q09Page5040At6753 q09Page5040At6771) (Ladder.pair (f:=q09.test) (a:=6789) (b:=6807) (n:=18) (m:=3) rfl q09Page5040At6789 q09Page5040At6807)))

#print axioms q09Page5040

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
