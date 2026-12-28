module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine31P0 : ∀ i < 512, Fine profile (253952+i) := by decide +kernel
private theorem fine31P1 : ∀ i < 512, Fine profile (254464+i) := by decide +kernel
private theorem fine31P2 : ∀ i < 512, Fine profile (254976+i) := by decide +kernel
private theorem fine31P3 : ∀ i < 512, Fine profile (255488+i) := by decide +kernel
private theorem fine31P4 : ∀ i < 512, Fine profile (256000+i) := by decide +kernel
private theorem fine31P5 : ∀ i < 512, Fine profile (256512+i) := by decide +kernel
private theorem fine31P6 : ∀ i < 512, Fine profile (257024+i) := by decide +kernel
private theorem fine31P7 : ∀ i < 512, Fine profile (257536+i) := by decide +kernel
private theorem fine31P8 : ∀ i < 512, Fine profile (258048+i) := by decide +kernel
private theorem fine31P9 : ∀ i < 512, Fine profile (258560+i) := by decide +kernel
private theorem fine31P10 : ∀ i < 512, Fine profile (259072+i) := by decide +kernel
private theorem fine31P11 : ∀ i < 512, Fine profile (259584+i) := by decide +kernel
private theorem fine31P12 : ∀ i < 512, Fine profile (260096+i) := by decide +kernel
private theorem fine31P13 : ∀ i < 512, Fine profile (260608+i) := by decide +kernel
private theorem fine31P14 : ∀ i < 512, Fine profile (261120+i) := by decide +kernel
private theorem fine31P15 : ∀ i < 512, Fine profile (261632+i) := by decide +kernel
theorem fine31 : ∀ i < 8192, Fine profile (253952+i) :=
  (combine (combine (combine (combine fine31P0 fine31P1) (combine fine31P2 fine31P3)) (combine (combine fine31P4 fine31P5) (combine fine31P6 fine31P7))) (combine (combine (combine fine31P8 fine31P9) (combine fine31P10 fine31P11)) (combine (combine fine31P12 fine31P13) (combine fine31P14 fine31P15))))
#print axioms fine31

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
