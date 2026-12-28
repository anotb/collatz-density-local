module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine29P0 : ∀ i < 512, Fine profile (237568+i) := by decide +kernel
private theorem fine29P1 : ∀ i < 512, Fine profile (238080+i) := by decide +kernel
private theorem fine29P2 : ∀ i < 512, Fine profile (238592+i) := by decide +kernel
private theorem fine29P3 : ∀ i < 512, Fine profile (239104+i) := by decide +kernel
private theorem fine29P4 : ∀ i < 512, Fine profile (239616+i) := by decide +kernel
private theorem fine29P5 : ∀ i < 512, Fine profile (240128+i) := by decide +kernel
private theorem fine29P6 : ∀ i < 512, Fine profile (240640+i) := by decide +kernel
private theorem fine29P7 : ∀ i < 512, Fine profile (241152+i) := by decide +kernel
private theorem fine29P8 : ∀ i < 512, Fine profile (241664+i) := by decide +kernel
private theorem fine29P9 : ∀ i < 512, Fine profile (242176+i) := by decide +kernel
private theorem fine29P10 : ∀ i < 512, Fine profile (242688+i) := by decide +kernel
private theorem fine29P11 : ∀ i < 512, Fine profile (243200+i) := by decide +kernel
private theorem fine29P12 : ∀ i < 512, Fine profile (243712+i) := by decide +kernel
private theorem fine29P13 : ∀ i < 512, Fine profile (244224+i) := by decide +kernel
private theorem fine29P14 : ∀ i < 512, Fine profile (244736+i) := by decide +kernel
private theorem fine29P15 : ∀ i < 512, Fine profile (245248+i) := by decide +kernel
theorem fine29 : ∀ i < 8192, Fine profile (237568+i) :=
  (combine (combine (combine (combine fine29P0 fine29P1) (combine fine29P2 fine29P3)) (combine (combine fine29P4 fine29P5) (combine fine29P6 fine29P7))) (combine (combine (combine fine29P8 fine29P9) (combine fine29P10 fine29P11)) (combine (combine fine29P12 fine29P13) (combine fine29P14 fine29P15))))
#print axioms fine29

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
