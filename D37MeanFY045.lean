module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine45P0 : ∀ i < 512, Fine profile (368640+i) := by decide +kernel
private theorem fine45P1 : ∀ i < 512, Fine profile (369152+i) := by decide +kernel
private theorem fine45P2 : ∀ i < 512, Fine profile (369664+i) := by decide +kernel
private theorem fine45P3 : ∀ i < 512, Fine profile (370176+i) := by decide +kernel
private theorem fine45P4 : ∀ i < 512, Fine profile (370688+i) := by decide +kernel
private theorem fine45P5 : ∀ i < 512, Fine profile (371200+i) := by decide +kernel
private theorem fine45P6 : ∀ i < 512, Fine profile (371712+i) := by decide +kernel
private theorem fine45P7 : ∀ i < 512, Fine profile (372224+i) := by decide +kernel
private theorem fine45P8 : ∀ i < 512, Fine profile (372736+i) := by decide +kernel
private theorem fine45P9 : ∀ i < 512, Fine profile (373248+i) := by decide +kernel
private theorem fine45P10 : ∀ i < 512, Fine profile (373760+i) := by decide +kernel
private theorem fine45P11 : ∀ i < 512, Fine profile (374272+i) := by decide +kernel
private theorem fine45P12 : ∀ i < 512, Fine profile (374784+i) := by decide +kernel
private theorem fine45P13 : ∀ i < 512, Fine profile (375296+i) := by decide +kernel
private theorem fine45P14 : ∀ i < 512, Fine profile (375808+i) := by decide +kernel
private theorem fine45P15 : ∀ i < 512, Fine profile (376320+i) := by decide +kernel
theorem fine45 : ∀ i < 8192, Fine profile (368640+i) :=
  (combine (combine (combine (combine fine45P0 fine45P1) (combine fine45P2 fine45P3)) (combine (combine fine45P4 fine45P5) (combine fine45P6 fine45P7))) (combine (combine (combine fine45P8 fine45P9) (combine fine45P10 fine45P11)) (combine (combine fine45P12 fine45P13) (combine fine45P14 fine45P15))))
#print axioms fine45

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
