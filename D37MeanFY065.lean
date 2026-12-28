module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine65P0 : ∀ i < 512, Fine profile (532480+i) := by decide +kernel
private theorem fine65P1 : ∀ i < 512, Fine profile (532992+i) := by decide +kernel
private theorem fine65P2 : ∀ i < 512, Fine profile (533504+i) := by decide +kernel
private theorem fine65P3 : ∀ i < 512, Fine profile (534016+i) := by decide +kernel
private theorem fine65P4 : ∀ i < 512, Fine profile (534528+i) := by decide +kernel
private theorem fine65P5 : ∀ i < 512, Fine profile (535040+i) := by decide +kernel
private theorem fine65P6 : ∀ i < 512, Fine profile (535552+i) := by decide +kernel
private theorem fine65P7 : ∀ i < 512, Fine profile (536064+i) := by decide +kernel
private theorem fine65P8 : ∀ i < 512, Fine profile (536576+i) := by decide +kernel
private theorem fine65P9 : ∀ i < 512, Fine profile (537088+i) := by decide +kernel
private theorem fine65P10 : ∀ i < 512, Fine profile (537600+i) := by decide +kernel
private theorem fine65P11 : ∀ i < 512, Fine profile (538112+i) := by decide +kernel
private theorem fine65P12 : ∀ i < 512, Fine profile (538624+i) := by decide +kernel
private theorem fine65P13 : ∀ i < 512, Fine profile (539136+i) := by decide +kernel
private theorem fine65P14 : ∀ i < 512, Fine profile (539648+i) := by decide +kernel
private theorem fine65P15 : ∀ i < 512, Fine profile (540160+i) := by decide +kernel
theorem fine65 : ∀ i < 8192, Fine profile (532480+i) :=
  (combine (combine (combine (combine fine65P0 fine65P1) (combine fine65P2 fine65P3)) (combine (combine fine65P4 fine65P5) (combine fine65P6 fine65P7))) (combine (combine (combine fine65P8 fine65P9) (combine fine65P10 fine65P11)) (combine (combine fine65P12 fine65P13) (combine fine65P14 fine65P15))))
#print axioms fine65

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
