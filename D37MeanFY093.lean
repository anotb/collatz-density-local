module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine93P0 : ∀ i < 512, Fine profile (761856+i) := by decide +kernel
private theorem fine93P1 : ∀ i < 512, Fine profile (762368+i) := by decide +kernel
private theorem fine93P2 : ∀ i < 512, Fine profile (762880+i) := by decide +kernel
private theorem fine93P3 : ∀ i < 512, Fine profile (763392+i) := by decide +kernel
private theorem fine93P4 : ∀ i < 512, Fine profile (763904+i) := by decide +kernel
private theorem fine93P5 : ∀ i < 512, Fine profile (764416+i) := by decide +kernel
private theorem fine93P6 : ∀ i < 512, Fine profile (764928+i) := by decide +kernel
private theorem fine93P7 : ∀ i < 512, Fine profile (765440+i) := by decide +kernel
private theorem fine93P8 : ∀ i < 512, Fine profile (765952+i) := by decide +kernel
private theorem fine93P9 : ∀ i < 512, Fine profile (766464+i) := by decide +kernel
private theorem fine93P10 : ∀ i < 512, Fine profile (766976+i) := by decide +kernel
private theorem fine93P11 : ∀ i < 512, Fine profile (767488+i) := by decide +kernel
private theorem fine93P12 : ∀ i < 512, Fine profile (768000+i) := by decide +kernel
private theorem fine93P13 : ∀ i < 512, Fine profile (768512+i) := by decide +kernel
private theorem fine93P14 : ∀ i < 512, Fine profile (769024+i) := by decide +kernel
private theorem fine93P15 : ∀ i < 512, Fine profile (769536+i) := by decide +kernel
theorem fine93 : ∀ i < 8192, Fine profile (761856+i) :=
  (combine (combine (combine (combine fine93P0 fine93P1) (combine fine93P2 fine93P3)) (combine (combine fine93P4 fine93P5) (combine fine93P6 fine93P7))) (combine (combine (combine fine93P8 fine93P9) (combine fine93P10 fine93P11)) (combine (combine fine93P12 fine93P13) (combine fine93P14 fine93P15))))
#print axioms fine93

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
