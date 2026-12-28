module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine89P0 : ∀ i < 512, Fine profile (729088+i) := by decide +kernel
private theorem fine89P1 : ∀ i < 512, Fine profile (729600+i) := by decide +kernel
private theorem fine89P2 : ∀ i < 512, Fine profile (730112+i) := by decide +kernel
private theorem fine89P3 : ∀ i < 512, Fine profile (730624+i) := by decide +kernel
private theorem fine89P4 : ∀ i < 512, Fine profile (731136+i) := by decide +kernel
private theorem fine89P5 : ∀ i < 512, Fine profile (731648+i) := by decide +kernel
private theorem fine89P6 : ∀ i < 512, Fine profile (732160+i) := by decide +kernel
private theorem fine89P7 : ∀ i < 512, Fine profile (732672+i) := by decide +kernel
private theorem fine89P8 : ∀ i < 512, Fine profile (733184+i) := by decide +kernel
private theorem fine89P9 : ∀ i < 512, Fine profile (733696+i) := by decide +kernel
private theorem fine89P10 : ∀ i < 512, Fine profile (734208+i) := by decide +kernel
private theorem fine89P11 : ∀ i < 512, Fine profile (734720+i) := by decide +kernel
private theorem fine89P12 : ∀ i < 512, Fine profile (735232+i) := by decide +kernel
private theorem fine89P13 : ∀ i < 512, Fine profile (735744+i) := by decide +kernel
private theorem fine89P14 : ∀ i < 512, Fine profile (736256+i) := by decide +kernel
private theorem fine89P15 : ∀ i < 512, Fine profile (736768+i) := by decide +kernel
theorem fine89 : ∀ i < 8192, Fine profile (729088+i) :=
  (combine (combine (combine (combine fine89P0 fine89P1) (combine fine89P2 fine89P3)) (combine (combine fine89P4 fine89P5) (combine fine89P6 fine89P7))) (combine (combine (combine fine89P8 fine89P9) (combine fine89P10 fine89P11)) (combine (combine fine89P12 fine89P13) (combine fine89P14 fine89P15))))
#print axioms fine89

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
