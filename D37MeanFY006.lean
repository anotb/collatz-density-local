module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine6P0 : ∀ i < 512, Fine profile (49152+i) := by decide +kernel
private theorem fine6P1 : ∀ i < 512, Fine profile (49664+i) := by decide +kernel
private theorem fine6P2 : ∀ i < 512, Fine profile (50176+i) := by decide +kernel
private theorem fine6P3 : ∀ i < 512, Fine profile (50688+i) := by decide +kernel
private theorem fine6P4 : ∀ i < 512, Fine profile (51200+i) := by decide +kernel
private theorem fine6P5 : ∀ i < 512, Fine profile (51712+i) := by decide +kernel
private theorem fine6P6 : ∀ i < 512, Fine profile (52224+i) := by decide +kernel
private theorem fine6P7 : ∀ i < 512, Fine profile (52736+i) := by decide +kernel
private theorem fine6P8 : ∀ i < 512, Fine profile (53248+i) := by decide +kernel
private theorem fine6P9 : ∀ i < 512, Fine profile (53760+i) := by decide +kernel
private theorem fine6P10 : ∀ i < 512, Fine profile (54272+i) := by decide +kernel
private theorem fine6P11 : ∀ i < 512, Fine profile (54784+i) := by decide +kernel
private theorem fine6P12 : ∀ i < 512, Fine profile (55296+i) := by decide +kernel
private theorem fine6P13 : ∀ i < 512, Fine profile (55808+i) := by decide +kernel
private theorem fine6P14 : ∀ i < 512, Fine profile (56320+i) := by decide +kernel
private theorem fine6P15 : ∀ i < 512, Fine profile (56832+i) := by decide +kernel
theorem fine6 : ∀ i < 8192, Fine profile (49152+i) :=
  (combine (combine (combine (combine fine6P0 fine6P1) (combine fine6P2 fine6P3)) (combine (combine fine6P4 fine6P5) (combine fine6P6 fine6P7))) (combine (combine (combine fine6P8 fine6P9) (combine fine6P10 fine6P11)) (combine (combine fine6P12 fine6P13) (combine fine6P14 fine6P15))))
#print axioms fine6

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
