module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine23P0 : ∀ i < 512, Fine profile (188416+i) := by decide +kernel
private theorem fine23P1 : ∀ i < 512, Fine profile (188928+i) := by decide +kernel
private theorem fine23P2 : ∀ i < 512, Fine profile (189440+i) := by decide +kernel
private theorem fine23P3 : ∀ i < 512, Fine profile (189952+i) := by decide +kernel
private theorem fine23P4 : ∀ i < 512, Fine profile (190464+i) := by decide +kernel
private theorem fine23P5 : ∀ i < 512, Fine profile (190976+i) := by decide +kernel
private theorem fine23P6 : ∀ i < 512, Fine profile (191488+i) := by decide +kernel
private theorem fine23P7 : ∀ i < 512, Fine profile (192000+i) := by decide +kernel
private theorem fine23P8 : ∀ i < 512, Fine profile (192512+i) := by decide +kernel
private theorem fine23P9 : ∀ i < 512, Fine profile (193024+i) := by decide +kernel
private theorem fine23P10 : ∀ i < 512, Fine profile (193536+i) := by decide +kernel
private theorem fine23P11 : ∀ i < 512, Fine profile (194048+i) := by decide +kernel
private theorem fine23P12 : ∀ i < 512, Fine profile (194560+i) := by decide +kernel
private theorem fine23P13 : ∀ i < 512, Fine profile (195072+i) := by decide +kernel
private theorem fine23P14 : ∀ i < 512, Fine profile (195584+i) := by decide +kernel
private theorem fine23P15 : ∀ i < 512, Fine profile (196096+i) := by decide +kernel
theorem fine23 : ∀ i < 8192, Fine profile (188416+i) :=
  (combine (combine (combine (combine fine23P0 fine23P1) (combine fine23P2 fine23P3)) (combine (combine fine23P4 fine23P5) (combine fine23P6 fine23P7))) (combine (combine (combine fine23P8 fine23P9) (combine fine23P10 fine23P11)) (combine (combine fine23P12 fine23P13) (combine fine23P14 fine23P15))))
#print axioms fine23

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
