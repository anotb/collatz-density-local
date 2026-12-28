module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine0P0 : ∀ i < 512, Fine profile (0+i) := by decide +kernel
private theorem fine0P1 : ∀ i < 512, Fine profile (512+i) := by decide +kernel
private theorem fine0P2 : ∀ i < 512, Fine profile (1024+i) := by decide +kernel
private theorem fine0P3 : ∀ i < 512, Fine profile (1536+i) := by decide +kernel
private theorem fine0P4 : ∀ i < 512, Fine profile (2048+i) := by decide +kernel
private theorem fine0P5 : ∀ i < 512, Fine profile (2560+i) := by decide +kernel
private theorem fine0P6 : ∀ i < 512, Fine profile (3072+i) := by decide +kernel
private theorem fine0P7 : ∀ i < 512, Fine profile (3584+i) := by decide +kernel
private theorem fine0P8 : ∀ i < 512, Fine profile (4096+i) := by decide +kernel
private theorem fine0P9 : ∀ i < 512, Fine profile (4608+i) := by decide +kernel
private theorem fine0P10 : ∀ i < 512, Fine profile (5120+i) := by decide +kernel
private theorem fine0P11 : ∀ i < 512, Fine profile (5632+i) := by decide +kernel
private theorem fine0P12 : ∀ i < 512, Fine profile (6144+i) := by decide +kernel
private theorem fine0P13 : ∀ i < 512, Fine profile (6656+i) := by decide +kernel
private theorem fine0P14 : ∀ i < 512, Fine profile (7168+i) := by decide +kernel
private theorem fine0P15 : ∀ i < 512, Fine profile (7680+i) := by decide +kernel
theorem fine0 : ∀ i < 8192, Fine profile (0+i) :=
  (combine (combine (combine (combine fine0P0 fine0P1) (combine fine0P2 fine0P3)) (combine (combine fine0P4 fine0P5) (combine fine0P6 fine0P7))) (combine (combine (combine fine0P8 fine0P9) (combine fine0P10 fine0P11)) (combine (combine fine0P12 fine0P13) (combine fine0P14 fine0P15))))
#print axioms fine0

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
