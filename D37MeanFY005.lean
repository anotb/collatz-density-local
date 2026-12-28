module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine5P0 : ∀ i < 512, Fine profile (40960+i) := by decide +kernel
private theorem fine5P1 : ∀ i < 512, Fine profile (41472+i) := by decide +kernel
private theorem fine5P2 : ∀ i < 512, Fine profile (41984+i) := by decide +kernel
private theorem fine5P3 : ∀ i < 512, Fine profile (42496+i) := by decide +kernel
private theorem fine5P4 : ∀ i < 512, Fine profile (43008+i) := by decide +kernel
private theorem fine5P5 : ∀ i < 512, Fine profile (43520+i) := by decide +kernel
private theorem fine5P6 : ∀ i < 512, Fine profile (44032+i) := by decide +kernel
private theorem fine5P7 : ∀ i < 512, Fine profile (44544+i) := by decide +kernel
private theorem fine5P8 : ∀ i < 512, Fine profile (45056+i) := by decide +kernel
private theorem fine5P9 : ∀ i < 512, Fine profile (45568+i) := by decide +kernel
private theorem fine5P10 : ∀ i < 512, Fine profile (46080+i) := by decide +kernel
private theorem fine5P11 : ∀ i < 512, Fine profile (46592+i) := by decide +kernel
private theorem fine5P12 : ∀ i < 512, Fine profile (47104+i) := by decide +kernel
private theorem fine5P13 : ∀ i < 512, Fine profile (47616+i) := by decide +kernel
private theorem fine5P14 : ∀ i < 512, Fine profile (48128+i) := by decide +kernel
private theorem fine5P15 : ∀ i < 512, Fine profile (48640+i) := by decide +kernel
theorem fine5 : ∀ i < 8192, Fine profile (40960+i) :=
  (combine (combine (combine (combine fine5P0 fine5P1) (combine fine5P2 fine5P3)) (combine (combine fine5P4 fine5P5) (combine fine5P6 fine5P7))) (combine (combine (combine fine5P8 fine5P9) (combine fine5P10 fine5P11)) (combine (combine fine5P12 fine5P13) (combine fine5P14 fine5P15))))
#print axioms fine5

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
