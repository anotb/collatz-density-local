module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine76P0 : ∀ i < 512, Fine profile (622592+i) := by decide +kernel
private theorem fine76P1 : ∀ i < 512, Fine profile (623104+i) := by decide +kernel
private theorem fine76P2 : ∀ i < 512, Fine profile (623616+i) := by decide +kernel
private theorem fine76P3 : ∀ i < 512, Fine profile (624128+i) := by decide +kernel
private theorem fine76P4 : ∀ i < 512, Fine profile (624640+i) := by decide +kernel
private theorem fine76P5 : ∀ i < 512, Fine profile (625152+i) := by decide +kernel
private theorem fine76P6 : ∀ i < 512, Fine profile (625664+i) := by decide +kernel
private theorem fine76P7 : ∀ i < 512, Fine profile (626176+i) := by decide +kernel
private theorem fine76P8 : ∀ i < 512, Fine profile (626688+i) := by decide +kernel
private theorem fine76P9 : ∀ i < 512, Fine profile (627200+i) := by decide +kernel
private theorem fine76P10 : ∀ i < 512, Fine profile (627712+i) := by decide +kernel
private theorem fine76P11 : ∀ i < 512, Fine profile (628224+i) := by decide +kernel
private theorem fine76P12 : ∀ i < 512, Fine profile (628736+i) := by decide +kernel
private theorem fine76P13 : ∀ i < 512, Fine profile (629248+i) := by decide +kernel
private theorem fine76P14 : ∀ i < 512, Fine profile (629760+i) := by decide +kernel
private theorem fine76P15 : ∀ i < 512, Fine profile (630272+i) := by decide +kernel
theorem fine76 : ∀ i < 8192, Fine profile (622592+i) :=
  (combine (combine (combine (combine fine76P0 fine76P1) (combine fine76P2 fine76P3)) (combine (combine fine76P4 fine76P5) (combine fine76P6 fine76P7))) (combine (combine (combine fine76P8 fine76P9) (combine fine76P10 fine76P11)) (combine (combine fine76P12 fine76P13) (combine fine76P14 fine76P15))))
#print axioms fine76

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
