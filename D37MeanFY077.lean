module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine77P0 : ∀ i < 512, Fine profile (630784+i) := by decide +kernel
private theorem fine77P1 : ∀ i < 512, Fine profile (631296+i) := by decide +kernel
private theorem fine77P2 : ∀ i < 512, Fine profile (631808+i) := by decide +kernel
private theorem fine77P3 : ∀ i < 512, Fine profile (632320+i) := by decide +kernel
private theorem fine77P4 : ∀ i < 512, Fine profile (632832+i) := by decide +kernel
private theorem fine77P5 : ∀ i < 512, Fine profile (633344+i) := by decide +kernel
private theorem fine77P6 : ∀ i < 512, Fine profile (633856+i) := by decide +kernel
private theorem fine77P7 : ∀ i < 512, Fine profile (634368+i) := by decide +kernel
private theorem fine77P8 : ∀ i < 512, Fine profile (634880+i) := by decide +kernel
private theorem fine77P9 : ∀ i < 512, Fine profile (635392+i) := by decide +kernel
private theorem fine77P10 : ∀ i < 512, Fine profile (635904+i) := by decide +kernel
private theorem fine77P11 : ∀ i < 512, Fine profile (636416+i) := by decide +kernel
private theorem fine77P12 : ∀ i < 512, Fine profile (636928+i) := by decide +kernel
private theorem fine77P13 : ∀ i < 512, Fine profile (637440+i) := by decide +kernel
private theorem fine77P14 : ∀ i < 512, Fine profile (637952+i) := by decide +kernel
private theorem fine77P15 : ∀ i < 512, Fine profile (638464+i) := by decide +kernel
theorem fine77 : ∀ i < 8192, Fine profile (630784+i) :=
  (combine (combine (combine (combine fine77P0 fine77P1) (combine fine77P2 fine77P3)) (combine (combine fine77P4 fine77P5) (combine fine77P6 fine77P7))) (combine (combine (combine fine77P8 fine77P9) (combine fine77P10 fine77P11)) (combine (combine fine77P12 fine77P13) (combine fine77P14 fine77P15))))
#print axioms fine77

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
