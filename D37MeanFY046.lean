module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine46P0 : ∀ i < 512, Fine profile (376832+i) := by decide +kernel
private theorem fine46P1 : ∀ i < 512, Fine profile (377344+i) := by decide +kernel
private theorem fine46P2 : ∀ i < 512, Fine profile (377856+i) := by decide +kernel
private theorem fine46P3 : ∀ i < 512, Fine profile (378368+i) := by decide +kernel
private theorem fine46P4 : ∀ i < 512, Fine profile (378880+i) := by decide +kernel
private theorem fine46P5 : ∀ i < 512, Fine profile (379392+i) := by decide +kernel
private theorem fine46P6 : ∀ i < 512, Fine profile (379904+i) := by decide +kernel
private theorem fine46P7 : ∀ i < 512, Fine profile (380416+i) := by decide +kernel
private theorem fine46P8 : ∀ i < 512, Fine profile (380928+i) := by decide +kernel
private theorem fine46P9 : ∀ i < 512, Fine profile (381440+i) := by decide +kernel
private theorem fine46P10 : ∀ i < 512, Fine profile (381952+i) := by decide +kernel
private theorem fine46P11 : ∀ i < 512, Fine profile (382464+i) := by decide +kernel
private theorem fine46P12 : ∀ i < 512, Fine profile (382976+i) := by decide +kernel
private theorem fine46P13 : ∀ i < 512, Fine profile (383488+i) := by decide +kernel
private theorem fine46P14 : ∀ i < 512, Fine profile (384000+i) := by decide +kernel
private theorem fine46P15 : ∀ i < 512, Fine profile (384512+i) := by decide +kernel
theorem fine46 : ∀ i < 8192, Fine profile (376832+i) :=
  (combine (combine (combine (combine fine46P0 fine46P1) (combine fine46P2 fine46P3)) (combine (combine fine46P4 fine46P5) (combine fine46P6 fine46P7))) (combine (combine (combine fine46P8 fine46P9) (combine fine46P10 fine46P11)) (combine (combine fine46P12 fine46P13) (combine fine46P14 fine46P15))))
#print axioms fine46

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
