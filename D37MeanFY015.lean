module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine15P0 : ∀ i < 512, Fine profile (122880+i) := by decide +kernel
private theorem fine15P1 : ∀ i < 512, Fine profile (123392+i) := by decide +kernel
private theorem fine15P2 : ∀ i < 512, Fine profile (123904+i) := by decide +kernel
private theorem fine15P3 : ∀ i < 512, Fine profile (124416+i) := by decide +kernel
private theorem fine15P4 : ∀ i < 512, Fine profile (124928+i) := by decide +kernel
private theorem fine15P5 : ∀ i < 512, Fine profile (125440+i) := by decide +kernel
private theorem fine15P6 : ∀ i < 512, Fine profile (125952+i) := by decide +kernel
private theorem fine15P7 : ∀ i < 512, Fine profile (126464+i) := by decide +kernel
private theorem fine15P8 : ∀ i < 512, Fine profile (126976+i) := by decide +kernel
private theorem fine15P9 : ∀ i < 512, Fine profile (127488+i) := by decide +kernel
private theorem fine15P10 : ∀ i < 512, Fine profile (128000+i) := by decide +kernel
private theorem fine15P11 : ∀ i < 512, Fine profile (128512+i) := by decide +kernel
private theorem fine15P12 : ∀ i < 512, Fine profile (129024+i) := by decide +kernel
private theorem fine15P13 : ∀ i < 512, Fine profile (129536+i) := by decide +kernel
private theorem fine15P14 : ∀ i < 512, Fine profile (130048+i) := by decide +kernel
private theorem fine15P15 : ∀ i < 512, Fine profile (130560+i) := by decide +kernel
theorem fine15 : ∀ i < 8192, Fine profile (122880+i) :=
  (combine (combine (combine (combine fine15P0 fine15P1) (combine fine15P2 fine15P3)) (combine (combine fine15P4 fine15P5) (combine fine15P6 fine15P7))) (combine (combine (combine fine15P8 fine15P9) (combine fine15P10 fine15P11)) (combine (combine fine15P12 fine15P13) (combine fine15P14 fine15P15))))
#print axioms fine15

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
