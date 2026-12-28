module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine21P0 : ∀ i < 512, Fine profile (172032+i) := by decide +kernel
private theorem fine21P1 : ∀ i < 512, Fine profile (172544+i) := by decide +kernel
private theorem fine21P2 : ∀ i < 512, Fine profile (173056+i) := by decide +kernel
private theorem fine21P3 : ∀ i < 512, Fine profile (173568+i) := by decide +kernel
private theorem fine21P4 : ∀ i < 512, Fine profile (174080+i) := by decide +kernel
private theorem fine21P5 : ∀ i < 512, Fine profile (174592+i) := by decide +kernel
private theorem fine21P6 : ∀ i < 512, Fine profile (175104+i) := by decide +kernel
private theorem fine21P7 : ∀ i < 512, Fine profile (175616+i) := by decide +kernel
private theorem fine21P8 : ∀ i < 512, Fine profile (176128+i) := by decide +kernel
private theorem fine21P9 : ∀ i < 512, Fine profile (176640+i) := by decide +kernel
private theorem fine21P10 : ∀ i < 512, Fine profile (177152+i) := by decide +kernel
private theorem fine21P11 : ∀ i < 512, Fine profile (177664+i) := by decide +kernel
private theorem fine21P12 : ∀ i < 512, Fine profile (178176+i) := by decide +kernel
private theorem fine21P13 : ∀ i < 512, Fine profile (178688+i) := by decide +kernel
private theorem fine21P14 : ∀ i < 512, Fine profile (179200+i) := by decide +kernel
private theorem fine21P15 : ∀ i < 512, Fine profile (179712+i) := by decide +kernel
theorem fine21 : ∀ i < 8192, Fine profile (172032+i) :=
  (combine (combine (combine (combine fine21P0 fine21P1) (combine fine21P2 fine21P3)) (combine (combine fine21P4 fine21P5) (combine fine21P6 fine21P7))) (combine (combine (combine fine21P8 fine21P9) (combine fine21P10 fine21P11)) (combine (combine fine21P12 fine21P13) (combine fine21P14 fine21P15))))
#print axioms fine21

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
