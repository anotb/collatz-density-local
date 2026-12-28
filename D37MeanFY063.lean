module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine63P0 : ∀ i < 512, Fine profile (516096+i) := by decide +kernel
private theorem fine63P1 : ∀ i < 512, Fine profile (516608+i) := by decide +kernel
private theorem fine63P2 : ∀ i < 512, Fine profile (517120+i) := by decide +kernel
private theorem fine63P3 : ∀ i < 512, Fine profile (517632+i) := by decide +kernel
private theorem fine63P4 : ∀ i < 512, Fine profile (518144+i) := by decide +kernel
private theorem fine63P5 : ∀ i < 512, Fine profile (518656+i) := by decide +kernel
private theorem fine63P6 : ∀ i < 512, Fine profile (519168+i) := by decide +kernel
private theorem fine63P7 : ∀ i < 512, Fine profile (519680+i) := by decide +kernel
private theorem fine63P8 : ∀ i < 512, Fine profile (520192+i) := by decide +kernel
private theorem fine63P9 : ∀ i < 512, Fine profile (520704+i) := by decide +kernel
private theorem fine63P10 : ∀ i < 512, Fine profile (521216+i) := by decide +kernel
private theorem fine63P11 : ∀ i < 512, Fine profile (521728+i) := by decide +kernel
private theorem fine63P12 : ∀ i < 512, Fine profile (522240+i) := by decide +kernel
private theorem fine63P13 : ∀ i < 512, Fine profile (522752+i) := by decide +kernel
private theorem fine63P14 : ∀ i < 512, Fine profile (523264+i) := by decide +kernel
private theorem fine63P15 : ∀ i < 512, Fine profile (523776+i) := by decide +kernel
theorem fine63 : ∀ i < 8192, Fine profile (516096+i) :=
  (combine (combine (combine (combine fine63P0 fine63P1) (combine fine63P2 fine63P3)) (combine (combine fine63P4 fine63P5) (combine fine63P6 fine63P7))) (combine (combine (combine fine63P8 fine63P9) (combine fine63P10 fine63P11)) (combine (combine fine63P12 fine63P13) (combine fine63P14 fine63P15))))
#print axioms fine63

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
