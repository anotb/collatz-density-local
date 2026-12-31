module
public import D37DeltaBloomSet13Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q13Page5040At6457 : Lite.pack q13.test 6457 18 = true := by decide +kernel
theorem q13Page5040At6475 : Lite.pack q13.test 6475 18 = true := by decide +kernel
theorem q13Page5040At6493 : Lite.pack q13.test 6493 18 = true := by decide +kernel
theorem q13Page5040At6511 : Lite.pack q13.test 6511 18 = true := by decide +kernel
theorem q13Page5040At6529 : Lite.pack q13.test 6529 18 = true := by decide +kernel
theorem q13Page5040At6547 : Lite.pack q13.test 6547 18 = true := by decide +kernel
theorem q13Page5040At6565 : Lite.pack q13.test 6565 18 = true := by decide +kernel
theorem q13Page5040At6583 : Lite.pack q13.test 6583 18 = true := by decide +kernel
theorem q13Page5040At6601 : Lite.pack q13.test 6601 18 = true := by decide +kernel
theorem q13Page5040At6619 : Lite.pack q13.test 6619 18 = true := by decide +kernel
theorem q13Page5040At6637 : Lite.pack q13.test 6637 18 = true := by decide +kernel
theorem q13Page5040At6655 : Lite.pack q13.test 6655 18 = true := by decide +kernel
theorem q13Page5040At6673 : Lite.pack q13.test 6673 18 = true := by decide +kernel
theorem q13Page5040At6691 : Lite.pack q13.test 6691 18 = true := by decide +kernel
theorem q13Page5040At6709 : Lite.pack q13.test 6709 18 = true := by decide +kernel
theorem q13Page5040At6727 : Lite.pack q13.test 6727 18 = true := by decide +kernel
theorem q13Page5040At6745 : Lite.pack q13.test 6745 18 = true := by decide +kernel
theorem q13Page5040At6763 : Lite.pack q13.test 6763 18 = true := by decide +kernel
theorem q13Page5040At6781 : Lite.pack q13.test 6781 18 = true := by decide +kernel
theorem q13Page5040At6799 : Lite.pack q13.test 6799 18 = true := by decide +kernel
theorem q13Page5040At6817 : Lite.pack q13.test 6817 18 = true := by decide +kernel
theorem q13Page5040At6835 : Lite.pack q13.test 6835 18 = true := by decide +kernel
theorem q13Page5040At6853 : Lite.pack q13.test 6853 18 = true := by decide +kernel
theorem q13Page5040At6871 : Lite.pack q13.test 6871 18 = true := by decide +kernel
theorem q13Page5040At6889 : Lite.pack q13.test 6889 18 = true := by decide +kernel
theorem q13Page5040At6907 : Lite.pack q13.test 6907 18 = true := by decide +kernel
theorem q13Page5040At6925 : Lite.pack q13.test 6925 18 = true := by decide +kernel
theorem q13Page5040At6943 : Lite.pack q13.test 6943 18 = true := by decide +kernel
theorem q13Page5040At6961 : Lite.pack q13.test 6961 18 = true := by decide +kernel
theorem q13Page5040At6979 : Lite.pack q13.test 6979 16 = true := by decide +kernel

theorem q13Page5040 : Lite.pack q13.test 6457 538 = true :=
  (Ladder.pair (f:=q13.test) (a:=6457) (b:=6745) (n:=288) (m:=250) rfl (Ladder.pair (f:=q13.test) (a:=6457) (b:=6601) (n:=144) (m:=144) rfl (Ladder.pair (f:=q13.test) (a:=6457) (b:=6529) (n:=72) (m:=72) rfl (Ladder.pair (f:=q13.test) (a:=6457) (b:=6493) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=6457) (b:=6475) (n:=18) (m:=18) rfl q13Page5040At6457 q13Page5040At6475) (Ladder.pair (f:=q13.test) (a:=6493) (b:=6511) (n:=18) (m:=18) rfl q13Page5040At6493 q13Page5040At6511)) (Ladder.pair (f:=q13.test) (a:=6529) (b:=6565) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=6529) (b:=6547) (n:=18) (m:=18) rfl q13Page5040At6529 q13Page5040At6547) (Ladder.pair (f:=q13.test) (a:=6565) (b:=6583) (n:=18) (m:=18) rfl q13Page5040At6565 q13Page5040At6583))) (Ladder.pair (f:=q13.test) (a:=6601) (b:=6673) (n:=72) (m:=72) rfl (Ladder.pair (f:=q13.test) (a:=6601) (b:=6637) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=6601) (b:=6619) (n:=18) (m:=18) rfl q13Page5040At6601 q13Page5040At6619) (Ladder.pair (f:=q13.test) (a:=6637) (b:=6655) (n:=18) (m:=18) rfl q13Page5040At6637 q13Page5040At6655)) (Ladder.pair (f:=q13.test) (a:=6673) (b:=6709) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=6673) (b:=6691) (n:=18) (m:=18) rfl q13Page5040At6673 q13Page5040At6691) (Ladder.pair (f:=q13.test) (a:=6709) (b:=6727) (n:=18) (m:=18) rfl q13Page5040At6709 q13Page5040At6727)))) (Ladder.pair (f:=q13.test) (a:=6745) (b:=6889) (n:=144) (m:=106) rfl (Ladder.pair (f:=q13.test) (a:=6745) (b:=6817) (n:=72) (m:=72) rfl (Ladder.pair (f:=q13.test) (a:=6745) (b:=6781) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=6745) (b:=6763) (n:=18) (m:=18) rfl q13Page5040At6745 q13Page5040At6763) (Ladder.pair (f:=q13.test) (a:=6781) (b:=6799) (n:=18) (m:=18) rfl q13Page5040At6781 q13Page5040At6799)) (Ladder.pair (f:=q13.test) (a:=6817) (b:=6853) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=6817) (b:=6835) (n:=18) (m:=18) rfl q13Page5040At6817 q13Page5040At6835) (Ladder.pair (f:=q13.test) (a:=6853) (b:=6871) (n:=18) (m:=18) rfl q13Page5040At6853 q13Page5040At6871))) (Ladder.pair (f:=q13.test) (a:=6889) (b:=6961) (n:=72) (m:=34) rfl (Ladder.pair (f:=q13.test) (a:=6889) (b:=6925) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=6889) (b:=6907) (n:=18) (m:=18) rfl q13Page5040At6889 q13Page5040At6907) (Ladder.pair (f:=q13.test) (a:=6925) (b:=6943) (n:=18) (m:=18) rfl q13Page5040At6925 q13Page5040At6943)) (Ladder.pair (f:=q13.test) (a:=6961) (b:=6979) (n:=18) (m:=16) rfl q13Page5040At6961 q13Page5040At6979))))

#print axioms q13Page5040

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
