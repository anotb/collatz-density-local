module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine88P0 : ∀ i < 512, Fine profile (720896+i) := by decide +kernel
private theorem fine88P1 : ∀ i < 512, Fine profile (721408+i) := by decide +kernel
private theorem fine88P2 : ∀ i < 512, Fine profile (721920+i) := by decide +kernel
private theorem fine88P3 : ∀ i < 512, Fine profile (722432+i) := by decide +kernel
private theorem fine88P4 : ∀ i < 512, Fine profile (722944+i) := by decide +kernel
private theorem fine88P5 : ∀ i < 512, Fine profile (723456+i) := by decide +kernel
private theorem fine88P6 : ∀ i < 512, Fine profile (723968+i) := by decide +kernel
private theorem fine88P7 : ∀ i < 512, Fine profile (724480+i) := by decide +kernel
private theorem fine88P8 : ∀ i < 512, Fine profile (724992+i) := by decide +kernel
private theorem fine88P9 : ∀ i < 512, Fine profile (725504+i) := by decide +kernel
private theorem fine88P10 : ∀ i < 512, Fine profile (726016+i) := by decide +kernel
private theorem fine88P11 : ∀ i < 512, Fine profile (726528+i) := by decide +kernel
private theorem fine88P12 : ∀ i < 512, Fine profile (727040+i) := by decide +kernel
private theorem fine88P13 : ∀ i < 512, Fine profile (727552+i) := by decide +kernel
private theorem fine88P14 : ∀ i < 512, Fine profile (728064+i) := by decide +kernel
private theorem fine88P15 : ∀ i < 512, Fine profile (728576+i) := by decide +kernel
theorem fine88 : ∀ i < 8192, Fine profile (720896+i) :=
  (combine (combine (combine (combine fine88P0 fine88P1) (combine fine88P2 fine88P3)) (combine (combine fine88P4 fine88P5) (combine fine88P6 fine88P7))) (combine (combine (combine fine88P8 fine88P9) (combine fine88P10 fine88P11)) (combine (combine fine88P12 fine88P13) (combine fine88P14 fine88P15))))
#print axioms fine88

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
