module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine69P0 : ∀ i < 512, Fine profile (565248+i) := by decide +kernel
private theorem fine69P1 : ∀ i < 512, Fine profile (565760+i) := by decide +kernel
private theorem fine69P2 : ∀ i < 512, Fine profile (566272+i) := by decide +kernel
private theorem fine69P3 : ∀ i < 512, Fine profile (566784+i) := by decide +kernel
private theorem fine69P4 : ∀ i < 512, Fine profile (567296+i) := by decide +kernel
private theorem fine69P5 : ∀ i < 512, Fine profile (567808+i) := by decide +kernel
private theorem fine69P6 : ∀ i < 512, Fine profile (568320+i) := by decide +kernel
private theorem fine69P7 : ∀ i < 512, Fine profile (568832+i) := by decide +kernel
private theorem fine69P8 : ∀ i < 512, Fine profile (569344+i) := by decide +kernel
private theorem fine69P9 : ∀ i < 512, Fine profile (569856+i) := by decide +kernel
private theorem fine69P10 : ∀ i < 512, Fine profile (570368+i) := by decide +kernel
private theorem fine69P11 : ∀ i < 512, Fine profile (570880+i) := by decide +kernel
private theorem fine69P12 : ∀ i < 512, Fine profile (571392+i) := by decide +kernel
private theorem fine69P13 : ∀ i < 512, Fine profile (571904+i) := by decide +kernel
private theorem fine69P14 : ∀ i < 512, Fine profile (572416+i) := by decide +kernel
private theorem fine69P15 : ∀ i < 512, Fine profile (572928+i) := by decide +kernel
theorem fine69 : ∀ i < 8192, Fine profile (565248+i) :=
  (combine (combine (combine (combine fine69P0 fine69P1) (combine fine69P2 fine69P3)) (combine (combine fine69P4 fine69P5) (combine fine69P6 fine69P7))) (combine (combine (combine fine69P8 fine69P9) (combine fine69P10 fine69P11)) (combine (combine fine69P12 fine69P13) (combine fine69P14 fine69P15))))
#print axioms fine69

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
