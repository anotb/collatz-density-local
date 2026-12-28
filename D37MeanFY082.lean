module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine82P0 : ∀ i < 512, Fine profile (671744+i) := by decide +kernel
private theorem fine82P1 : ∀ i < 512, Fine profile (672256+i) := by decide +kernel
private theorem fine82P2 : ∀ i < 512, Fine profile (672768+i) := by decide +kernel
private theorem fine82P3 : ∀ i < 512, Fine profile (673280+i) := by decide +kernel
private theorem fine82P4 : ∀ i < 512, Fine profile (673792+i) := by decide +kernel
private theorem fine82P5 : ∀ i < 512, Fine profile (674304+i) := by decide +kernel
private theorem fine82P6 : ∀ i < 512, Fine profile (674816+i) := by decide +kernel
private theorem fine82P7 : ∀ i < 512, Fine profile (675328+i) := by decide +kernel
private theorem fine82P8 : ∀ i < 512, Fine profile (675840+i) := by decide +kernel
private theorem fine82P9 : ∀ i < 512, Fine profile (676352+i) := by decide +kernel
private theorem fine82P10 : ∀ i < 512, Fine profile (676864+i) := by decide +kernel
private theorem fine82P11 : ∀ i < 512, Fine profile (677376+i) := by decide +kernel
private theorem fine82P12 : ∀ i < 512, Fine profile (677888+i) := by decide +kernel
private theorem fine82P13 : ∀ i < 512, Fine profile (678400+i) := by decide +kernel
private theorem fine82P14 : ∀ i < 512, Fine profile (678912+i) := by decide +kernel
private theorem fine82P15 : ∀ i < 512, Fine profile (679424+i) := by decide +kernel
theorem fine82 : ∀ i < 8192, Fine profile (671744+i) :=
  (combine (combine (combine (combine fine82P0 fine82P1) (combine fine82P2 fine82P3)) (combine (combine fine82P4 fine82P5) (combine fine82P6 fine82P7))) (combine (combine (combine fine82P8 fine82P9) (combine fine82P10 fine82P11)) (combine (combine fine82P12 fine82P13) (combine fine82P14 fine82P15))))
#print axioms fine82

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
