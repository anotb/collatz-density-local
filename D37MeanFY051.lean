module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine51P0 : ∀ i < 512, Fine profile (417792+i) := by decide +kernel
private theorem fine51P1 : ∀ i < 512, Fine profile (418304+i) := by decide +kernel
private theorem fine51P2 : ∀ i < 512, Fine profile (418816+i) := by decide +kernel
private theorem fine51P3 : ∀ i < 512, Fine profile (419328+i) := by decide +kernel
private theorem fine51P4 : ∀ i < 512, Fine profile (419840+i) := by decide +kernel
private theorem fine51P5 : ∀ i < 512, Fine profile (420352+i) := by decide +kernel
private theorem fine51P6 : ∀ i < 512, Fine profile (420864+i) := by decide +kernel
private theorem fine51P7 : ∀ i < 512, Fine profile (421376+i) := by decide +kernel
private theorem fine51P8 : ∀ i < 512, Fine profile (421888+i) := by decide +kernel
private theorem fine51P9 : ∀ i < 512, Fine profile (422400+i) := by decide +kernel
private theorem fine51P10 : ∀ i < 512, Fine profile (422912+i) := by decide +kernel
private theorem fine51P11 : ∀ i < 512, Fine profile (423424+i) := by decide +kernel
private theorem fine51P12 : ∀ i < 512, Fine profile (423936+i) := by decide +kernel
private theorem fine51P13 : ∀ i < 512, Fine profile (424448+i) := by decide +kernel
private theorem fine51P14 : ∀ i < 512, Fine profile (424960+i) := by decide +kernel
private theorem fine51P15 : ∀ i < 512, Fine profile (425472+i) := by decide +kernel
theorem fine51 : ∀ i < 8192, Fine profile (417792+i) :=
  (combine (combine (combine (combine fine51P0 fine51P1) (combine fine51P2 fine51P3)) (combine (combine fine51P4 fine51P5) (combine fine51P6 fine51P7))) (combine (combine (combine fine51P8 fine51P9) (combine fine51P10 fine51P11)) (combine (combine fine51P12 fine51P13) (combine fine51P14 fine51P15))))
#print axioms fine51

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
