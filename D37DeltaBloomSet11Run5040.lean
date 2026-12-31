module
public import D37DeltaBloomSet11Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q11Page5040At6531 : Lite.pack q11.test 6531 18 = true := by decide +kernel
theorem q11Page5040At6549 : Lite.pack q11.test 6549 18 = true := by decide +kernel
theorem q11Page5040At6567 : Lite.pack q11.test 6567 18 = true := by decide +kernel
theorem q11Page5040At6585 : Lite.pack q11.test 6585 18 = true := by decide +kernel
theorem q11Page5040At6603 : Lite.pack q11.test 6603 18 = true := by decide +kernel
theorem q11Page5040At6621 : Lite.pack q11.test 6621 18 = true := by decide +kernel
theorem q11Page5040At6639 : Lite.pack q11.test 6639 18 = true := by decide +kernel
theorem q11Page5040At6657 : Lite.pack q11.test 6657 18 = true := by decide +kernel
theorem q11Page5040At6675 : Lite.pack q11.test 6675 18 = true := by decide +kernel
theorem q11Page5040At6693 : Lite.pack q11.test 6693 18 = true := by decide +kernel
theorem q11Page5040At6711 : Lite.pack q11.test 6711 18 = true := by decide +kernel
theorem q11Page5040At6729 : Lite.pack q11.test 6729 18 = true := by decide +kernel
theorem q11Page5040At6747 : Lite.pack q11.test 6747 18 = true := by decide +kernel
theorem q11Page5040At6765 : Lite.pack q11.test 6765 18 = true := by decide +kernel
theorem q11Page5040At6783 : Lite.pack q11.test 6783 18 = true := by decide +kernel
theorem q11Page5040At6801 : Lite.pack q11.test 6801 18 = true := by decide +kernel
theorem q11Page5040At6819 : Lite.pack q11.test 6819 18 = true := by decide +kernel
theorem q11Page5040At6837 : Lite.pack q11.test 6837 18 = true := by decide +kernel
theorem q11Page5040At6855 : Lite.pack q11.test 6855 18 = true := by decide +kernel
theorem q11Page5040At6873 : Lite.pack q11.test 6873 18 = true := by decide +kernel
theorem q11Page5040At6891 : Lite.pack q11.test 6891 18 = true := by decide +kernel
theorem q11Page5040At6909 : Lite.pack q11.test 6909 18 = true := by decide +kernel
theorem q11Page5040At6927 : Lite.pack q11.test 6927 18 = true := by decide +kernel
theorem q11Page5040At6945 : Lite.pack q11.test 6945 18 = true := by decide +kernel
theorem q11Page5040At6963 : Lite.pack q11.test 6963 18 = true := by decide +kernel
theorem q11Page5040At6981 : Lite.pack q11.test 6981 18 = true := by decide +kernel

theorem q11Page5040 : Lite.pack q11.test 6531 468 = true :=
  (Ladder.pair (f:=q11.test) (a:=6531) (b:=6819) (n:=288) (m:=180) rfl (Ladder.pair (f:=q11.test) (a:=6531) (b:=6675) (n:=144) (m:=144) rfl (Ladder.pair (f:=q11.test) (a:=6531) (b:=6603) (n:=72) (m:=72) rfl (Ladder.pair (f:=q11.test) (a:=6531) (b:=6567) (n:=36) (m:=36) rfl (Ladder.pair (f:=q11.test) (a:=6531) (b:=6549) (n:=18) (m:=18) rfl q11Page5040At6531 q11Page5040At6549) (Ladder.pair (f:=q11.test) (a:=6567) (b:=6585) (n:=18) (m:=18) rfl q11Page5040At6567 q11Page5040At6585)) (Ladder.pair (f:=q11.test) (a:=6603) (b:=6639) (n:=36) (m:=36) rfl (Ladder.pair (f:=q11.test) (a:=6603) (b:=6621) (n:=18) (m:=18) rfl q11Page5040At6603 q11Page5040At6621) (Ladder.pair (f:=q11.test) (a:=6639) (b:=6657) (n:=18) (m:=18) rfl q11Page5040At6639 q11Page5040At6657))) (Ladder.pair (f:=q11.test) (a:=6675) (b:=6747) (n:=72) (m:=72) rfl (Ladder.pair (f:=q11.test) (a:=6675) (b:=6711) (n:=36) (m:=36) rfl (Ladder.pair (f:=q11.test) (a:=6675) (b:=6693) (n:=18) (m:=18) rfl q11Page5040At6675 q11Page5040At6693) (Ladder.pair (f:=q11.test) (a:=6711) (b:=6729) (n:=18) (m:=18) rfl q11Page5040At6711 q11Page5040At6729)) (Ladder.pair (f:=q11.test) (a:=6747) (b:=6783) (n:=36) (m:=36) rfl (Ladder.pair (f:=q11.test) (a:=6747) (b:=6765) (n:=18) (m:=18) rfl q11Page5040At6747 q11Page5040At6765) (Ladder.pair (f:=q11.test) (a:=6783) (b:=6801) (n:=18) (m:=18) rfl q11Page5040At6783 q11Page5040At6801)))) (Ladder.pair (f:=q11.test) (a:=6819) (b:=6963) (n:=144) (m:=36) rfl (Ladder.pair (f:=q11.test) (a:=6819) (b:=6891) (n:=72) (m:=72) rfl (Ladder.pair (f:=q11.test) (a:=6819) (b:=6855) (n:=36) (m:=36) rfl (Ladder.pair (f:=q11.test) (a:=6819) (b:=6837) (n:=18) (m:=18) rfl q11Page5040At6819 q11Page5040At6837) (Ladder.pair (f:=q11.test) (a:=6855) (b:=6873) (n:=18) (m:=18) rfl q11Page5040At6855 q11Page5040At6873)) (Ladder.pair (f:=q11.test) (a:=6891) (b:=6927) (n:=36) (m:=36) rfl (Ladder.pair (f:=q11.test) (a:=6891) (b:=6909) (n:=18) (m:=18) rfl q11Page5040At6891 q11Page5040At6909) (Ladder.pair (f:=q11.test) (a:=6927) (b:=6945) (n:=18) (m:=18) rfl q11Page5040At6927 q11Page5040At6945))) (Ladder.pair (f:=q11.test) (a:=6963) (b:=6981) (n:=18) (m:=18) rfl q11Page5040At6963 q11Page5040At6981)))

#print axioms q11Page5040

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
