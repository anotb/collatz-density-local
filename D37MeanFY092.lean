module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine92P0 : ∀ i < 512, Fine profile (753664+i) := by decide +kernel
private theorem fine92P1 : ∀ i < 512, Fine profile (754176+i) := by decide +kernel
private theorem fine92P2 : ∀ i < 512, Fine profile (754688+i) := by decide +kernel
private theorem fine92P3 : ∀ i < 512, Fine profile (755200+i) := by decide +kernel
private theorem fine92P4 : ∀ i < 512, Fine profile (755712+i) := by decide +kernel
private theorem fine92P5 : ∀ i < 512, Fine profile (756224+i) := by decide +kernel
private theorem fine92P6 : ∀ i < 512, Fine profile (756736+i) := by decide +kernel
private theorem fine92P7 : ∀ i < 512, Fine profile (757248+i) := by decide +kernel
private theorem fine92P8 : ∀ i < 512, Fine profile (757760+i) := by decide +kernel
private theorem fine92P9 : ∀ i < 512, Fine profile (758272+i) := by decide +kernel
private theorem fine92P10 : ∀ i < 512, Fine profile (758784+i) := by decide +kernel
private theorem fine92P11 : ∀ i < 512, Fine profile (759296+i) := by decide +kernel
private theorem fine92P12 : ∀ i < 512, Fine profile (759808+i) := by decide +kernel
private theorem fine92P13 : ∀ i < 512, Fine profile (760320+i) := by decide +kernel
private theorem fine92P14 : ∀ i < 512, Fine profile (760832+i) := by decide +kernel
private theorem fine92P15 : ∀ i < 512, Fine profile (761344+i) := by decide +kernel
theorem fine92 : ∀ i < 8192, Fine profile (753664+i) :=
  (combine (combine (combine (combine fine92P0 fine92P1) (combine fine92P2 fine92P3)) (combine (combine fine92P4 fine92P5) (combine fine92P6 fine92P7))) (combine (combine (combine fine92P8 fine92P9) (combine fine92P10 fine92P11)) (combine (combine fine92P12 fine92P13) (combine fine92P14 fine92P15))))
#print axioms fine92

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
