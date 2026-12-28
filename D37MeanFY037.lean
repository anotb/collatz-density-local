module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine37P0 : ∀ i < 512, Fine profile (303104+i) := by decide +kernel
private theorem fine37P1 : ∀ i < 512, Fine profile (303616+i) := by decide +kernel
private theorem fine37P2 : ∀ i < 512, Fine profile (304128+i) := by decide +kernel
private theorem fine37P3 : ∀ i < 512, Fine profile (304640+i) := by decide +kernel
private theorem fine37P4 : ∀ i < 512, Fine profile (305152+i) := by decide +kernel
private theorem fine37P5 : ∀ i < 512, Fine profile (305664+i) := by decide +kernel
private theorem fine37P6 : ∀ i < 512, Fine profile (306176+i) := by decide +kernel
private theorem fine37P7 : ∀ i < 512, Fine profile (306688+i) := by decide +kernel
private theorem fine37P8 : ∀ i < 512, Fine profile (307200+i) := by decide +kernel
private theorem fine37P9 : ∀ i < 512, Fine profile (307712+i) := by decide +kernel
private theorem fine37P10 : ∀ i < 512, Fine profile (308224+i) := by decide +kernel
private theorem fine37P11 : ∀ i < 512, Fine profile (308736+i) := by decide +kernel
private theorem fine37P12 : ∀ i < 512, Fine profile (309248+i) := by decide +kernel
private theorem fine37P13 : ∀ i < 512, Fine profile (309760+i) := by decide +kernel
private theorem fine37P14 : ∀ i < 512, Fine profile (310272+i) := by decide +kernel
private theorem fine37P15 : ∀ i < 512, Fine profile (310784+i) := by decide +kernel
theorem fine37 : ∀ i < 8192, Fine profile (303104+i) :=
  (combine (combine (combine (combine fine37P0 fine37P1) (combine fine37P2 fine37P3)) (combine (combine fine37P4 fine37P5) (combine fine37P6 fine37P7))) (combine (combine (combine fine37P8 fine37P9) (combine fine37P10 fine37P11)) (combine (combine fine37P12 fine37P13) (combine fine37P14 fine37P15))))
#print axioms fine37

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
