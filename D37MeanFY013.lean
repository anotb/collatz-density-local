module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine13P0 : ∀ i < 512, Fine profile (106496+i) := by decide +kernel
private theorem fine13P1 : ∀ i < 512, Fine profile (107008+i) := by decide +kernel
private theorem fine13P2 : ∀ i < 512, Fine profile (107520+i) := by decide +kernel
private theorem fine13P3 : ∀ i < 512, Fine profile (108032+i) := by decide +kernel
private theorem fine13P4 : ∀ i < 512, Fine profile (108544+i) := by decide +kernel
private theorem fine13P5 : ∀ i < 512, Fine profile (109056+i) := by decide +kernel
private theorem fine13P6 : ∀ i < 512, Fine profile (109568+i) := by decide +kernel
private theorem fine13P7 : ∀ i < 512, Fine profile (110080+i) := by decide +kernel
private theorem fine13P8 : ∀ i < 512, Fine profile (110592+i) := by decide +kernel
private theorem fine13P9 : ∀ i < 512, Fine profile (111104+i) := by decide +kernel
private theorem fine13P10 : ∀ i < 512, Fine profile (111616+i) := by decide +kernel
private theorem fine13P11 : ∀ i < 512, Fine profile (112128+i) := by decide +kernel
private theorem fine13P12 : ∀ i < 512, Fine profile (112640+i) := by decide +kernel
private theorem fine13P13 : ∀ i < 512, Fine profile (113152+i) := by decide +kernel
private theorem fine13P14 : ∀ i < 512, Fine profile (113664+i) := by decide +kernel
private theorem fine13P15 : ∀ i < 512, Fine profile (114176+i) := by decide +kernel
theorem fine13 : ∀ i < 8192, Fine profile (106496+i) :=
  (combine (combine (combine (combine fine13P0 fine13P1) (combine fine13P2 fine13P3)) (combine (combine fine13P4 fine13P5) (combine fine13P6 fine13P7))) (combine (combine (combine fine13P8 fine13P9) (combine fine13P10 fine13P11)) (combine (combine fine13P12 fine13P13) (combine fine13P14 fine13P15))))
#print axioms fine13

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
