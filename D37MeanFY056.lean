module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine56P0 : ∀ i < 512, Fine profile (458752+i) := by decide +kernel
private theorem fine56P1 : ∀ i < 512, Fine profile (459264+i) := by decide +kernel
private theorem fine56P2 : ∀ i < 512, Fine profile (459776+i) := by decide +kernel
private theorem fine56P3 : ∀ i < 512, Fine profile (460288+i) := by decide +kernel
private theorem fine56P4 : ∀ i < 512, Fine profile (460800+i) := by decide +kernel
private theorem fine56P5 : ∀ i < 512, Fine profile (461312+i) := by decide +kernel
private theorem fine56P6 : ∀ i < 512, Fine profile (461824+i) := by decide +kernel
private theorem fine56P7 : ∀ i < 512, Fine profile (462336+i) := by decide +kernel
private theorem fine56P8 : ∀ i < 512, Fine profile (462848+i) := by decide +kernel
private theorem fine56P9 : ∀ i < 512, Fine profile (463360+i) := by decide +kernel
private theorem fine56P10 : ∀ i < 512, Fine profile (463872+i) := by decide +kernel
private theorem fine56P11 : ∀ i < 512, Fine profile (464384+i) := by decide +kernel
private theorem fine56P12 : ∀ i < 512, Fine profile (464896+i) := by decide +kernel
private theorem fine56P13 : ∀ i < 512, Fine profile (465408+i) := by decide +kernel
private theorem fine56P14 : ∀ i < 512, Fine profile (465920+i) := by decide +kernel
private theorem fine56P15 : ∀ i < 512, Fine profile (466432+i) := by decide +kernel
theorem fine56 : ∀ i < 8192, Fine profile (458752+i) :=
  (combine (combine (combine (combine fine56P0 fine56P1) (combine fine56P2 fine56P3)) (combine (combine fine56P4 fine56P5) (combine fine56P6 fine56P7))) (combine (combine (combine fine56P8 fine56P9) (combine fine56P10 fine56P11)) (combine (combine fine56P12 fine56P13) (combine fine56P14 fine56P15))))
#print axioms fine56

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
