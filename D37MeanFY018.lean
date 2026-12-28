module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine18P0 : ∀ i < 512, Fine profile (147456+i) := by decide +kernel
private theorem fine18P1 : ∀ i < 512, Fine profile (147968+i) := by decide +kernel
private theorem fine18P2 : ∀ i < 512, Fine profile (148480+i) := by decide +kernel
private theorem fine18P3 : ∀ i < 512, Fine profile (148992+i) := by decide +kernel
private theorem fine18P4 : ∀ i < 512, Fine profile (149504+i) := by decide +kernel
private theorem fine18P5 : ∀ i < 512, Fine profile (150016+i) := by decide +kernel
private theorem fine18P6 : ∀ i < 512, Fine profile (150528+i) := by decide +kernel
private theorem fine18P7 : ∀ i < 512, Fine profile (151040+i) := by decide +kernel
private theorem fine18P8 : ∀ i < 512, Fine profile (151552+i) := by decide +kernel
private theorem fine18P9 : ∀ i < 512, Fine profile (152064+i) := by decide +kernel
private theorem fine18P10 : ∀ i < 512, Fine profile (152576+i) := by decide +kernel
private theorem fine18P11 : ∀ i < 512, Fine profile (153088+i) := by decide +kernel
private theorem fine18P12 : ∀ i < 512, Fine profile (153600+i) := by decide +kernel
private theorem fine18P13 : ∀ i < 512, Fine profile (154112+i) := by decide +kernel
private theorem fine18P14 : ∀ i < 512, Fine profile (154624+i) := by decide +kernel
private theorem fine18P15 : ∀ i < 512, Fine profile (155136+i) := by decide +kernel
theorem fine18 : ∀ i < 8192, Fine profile (147456+i) :=
  (combine (combine (combine (combine fine18P0 fine18P1) (combine fine18P2 fine18P3)) (combine (combine fine18P4 fine18P5) (combine fine18P6 fine18P7))) (combine (combine (combine fine18P8 fine18P9) (combine fine18P10 fine18P11)) (combine (combine fine18P12 fine18P13) (combine fine18P14 fine18P15))))
#print axioms fine18

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
