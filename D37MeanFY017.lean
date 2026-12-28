module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine17P0 : ∀ i < 512, Fine profile (139264+i) := by decide +kernel
private theorem fine17P1 : ∀ i < 512, Fine profile (139776+i) := by decide +kernel
private theorem fine17P2 : ∀ i < 512, Fine profile (140288+i) := by decide +kernel
private theorem fine17P3 : ∀ i < 512, Fine profile (140800+i) := by decide +kernel
private theorem fine17P4 : ∀ i < 512, Fine profile (141312+i) := by decide +kernel
private theorem fine17P5 : ∀ i < 512, Fine profile (141824+i) := by decide +kernel
private theorem fine17P6 : ∀ i < 512, Fine profile (142336+i) := by decide +kernel
private theorem fine17P7 : ∀ i < 512, Fine profile (142848+i) := by decide +kernel
private theorem fine17P8 : ∀ i < 512, Fine profile (143360+i) := by decide +kernel
private theorem fine17P9 : ∀ i < 512, Fine profile (143872+i) := by decide +kernel
private theorem fine17P10 : ∀ i < 512, Fine profile (144384+i) := by decide +kernel
private theorem fine17P11 : ∀ i < 512, Fine profile (144896+i) := by decide +kernel
private theorem fine17P12 : ∀ i < 512, Fine profile (145408+i) := by decide +kernel
private theorem fine17P13 : ∀ i < 512, Fine profile (145920+i) := by decide +kernel
private theorem fine17P14 : ∀ i < 512, Fine profile (146432+i) := by decide +kernel
private theorem fine17P15 : ∀ i < 512, Fine profile (146944+i) := by decide +kernel
theorem fine17 : ∀ i < 8192, Fine profile (139264+i) :=
  (combine (combine (combine (combine fine17P0 fine17P1) (combine fine17P2 fine17P3)) (combine (combine fine17P4 fine17P5) (combine fine17P6 fine17P7))) (combine (combine (combine fine17P8 fine17P9) (combine fine17P10 fine17P11)) (combine (combine fine17P12 fine17P13) (combine fine17P14 fine17P15))))
#print axioms fine17

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
