module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine68P0 : ∀ i < 512, Fine profile (557056+i) := by decide +kernel
private theorem fine68P1 : ∀ i < 512, Fine profile (557568+i) := by decide +kernel
private theorem fine68P2 : ∀ i < 512, Fine profile (558080+i) := by decide +kernel
private theorem fine68P3 : ∀ i < 512, Fine profile (558592+i) := by decide +kernel
private theorem fine68P4 : ∀ i < 512, Fine profile (559104+i) := by decide +kernel
private theorem fine68P5 : ∀ i < 512, Fine profile (559616+i) := by decide +kernel
private theorem fine68P6 : ∀ i < 512, Fine profile (560128+i) := by decide +kernel
private theorem fine68P7 : ∀ i < 512, Fine profile (560640+i) := by decide +kernel
private theorem fine68P8 : ∀ i < 512, Fine profile (561152+i) := by decide +kernel
private theorem fine68P9 : ∀ i < 512, Fine profile (561664+i) := by decide +kernel
private theorem fine68P10 : ∀ i < 512, Fine profile (562176+i) := by decide +kernel
private theorem fine68P11 : ∀ i < 512, Fine profile (562688+i) := by decide +kernel
private theorem fine68P12 : ∀ i < 512, Fine profile (563200+i) := by decide +kernel
private theorem fine68P13 : ∀ i < 512, Fine profile (563712+i) := by decide +kernel
private theorem fine68P14 : ∀ i < 512, Fine profile (564224+i) := by decide +kernel
private theorem fine68P15 : ∀ i < 512, Fine profile (564736+i) := by decide +kernel
theorem fine68 : ∀ i < 8192, Fine profile (557056+i) :=
  (combine (combine (combine (combine fine68P0 fine68P1) (combine fine68P2 fine68P3)) (combine (combine fine68P4 fine68P5) (combine fine68P6 fine68P7))) (combine (combine (combine fine68P8 fine68P9) (combine fine68P10 fine68P11)) (combine (combine fine68P12 fine68P13) (combine fine68P14 fine68P15))))
#print axioms fine68

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
