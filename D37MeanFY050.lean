module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine50P0 : ∀ i < 512, Fine profile (409600+i) := by decide +kernel
private theorem fine50P1 : ∀ i < 512, Fine profile (410112+i) := by decide +kernel
private theorem fine50P2 : ∀ i < 512, Fine profile (410624+i) := by decide +kernel
private theorem fine50P3 : ∀ i < 512, Fine profile (411136+i) := by decide +kernel
private theorem fine50P4 : ∀ i < 512, Fine profile (411648+i) := by decide +kernel
private theorem fine50P5 : ∀ i < 512, Fine profile (412160+i) := by decide +kernel
private theorem fine50P6 : ∀ i < 512, Fine profile (412672+i) := by decide +kernel
private theorem fine50P7 : ∀ i < 512, Fine profile (413184+i) := by decide +kernel
private theorem fine50P8 : ∀ i < 512, Fine profile (413696+i) := by decide +kernel
private theorem fine50P9 : ∀ i < 512, Fine profile (414208+i) := by decide +kernel
private theorem fine50P10 : ∀ i < 512, Fine profile (414720+i) := by decide +kernel
private theorem fine50P11 : ∀ i < 512, Fine profile (415232+i) := by decide +kernel
private theorem fine50P12 : ∀ i < 512, Fine profile (415744+i) := by decide +kernel
private theorem fine50P13 : ∀ i < 512, Fine profile (416256+i) := by decide +kernel
private theorem fine50P14 : ∀ i < 512, Fine profile (416768+i) := by decide +kernel
private theorem fine50P15 : ∀ i < 512, Fine profile (417280+i) := by decide +kernel
theorem fine50 : ∀ i < 8192, Fine profile (409600+i) :=
  (combine (combine (combine (combine fine50P0 fine50P1) (combine fine50P2 fine50P3)) (combine (combine fine50P4 fine50P5) (combine fine50P6 fine50P7))) (combine (combine (combine fine50P8 fine50P9) (combine fine50P10 fine50P11)) (combine (combine fine50P12 fine50P13) (combine fine50P14 fine50P15))))
#print axioms fine50

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
