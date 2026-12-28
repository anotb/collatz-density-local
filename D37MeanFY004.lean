module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine4P0 : ∀ i < 512, Fine profile (32768+i) := by decide +kernel
private theorem fine4P1 : ∀ i < 512, Fine profile (33280+i) := by decide +kernel
private theorem fine4P2 : ∀ i < 512, Fine profile (33792+i) := by decide +kernel
private theorem fine4P3 : ∀ i < 512, Fine profile (34304+i) := by decide +kernel
private theorem fine4P4 : ∀ i < 512, Fine profile (34816+i) := by decide +kernel
private theorem fine4P5 : ∀ i < 512, Fine profile (35328+i) := by decide +kernel
private theorem fine4P6 : ∀ i < 512, Fine profile (35840+i) := by decide +kernel
private theorem fine4P7 : ∀ i < 512, Fine profile (36352+i) := by decide +kernel
private theorem fine4P8 : ∀ i < 512, Fine profile (36864+i) := by decide +kernel
private theorem fine4P9 : ∀ i < 512, Fine profile (37376+i) := by decide +kernel
private theorem fine4P10 : ∀ i < 512, Fine profile (37888+i) := by decide +kernel
private theorem fine4P11 : ∀ i < 512, Fine profile (38400+i) := by decide +kernel
private theorem fine4P12 : ∀ i < 512, Fine profile (38912+i) := by decide +kernel
private theorem fine4P13 : ∀ i < 512, Fine profile (39424+i) := by decide +kernel
private theorem fine4P14 : ∀ i < 512, Fine profile (39936+i) := by decide +kernel
private theorem fine4P15 : ∀ i < 512, Fine profile (40448+i) := by decide +kernel
theorem fine4 : ∀ i < 8192, Fine profile (32768+i) :=
  (combine (combine (combine (combine fine4P0 fine4P1) (combine fine4P2 fine4P3)) (combine (combine fine4P4 fine4P5) (combine fine4P6 fine4P7))) (combine (combine (combine fine4P8 fine4P9) (combine fine4P10 fine4P11)) (combine (combine fine4P12 fine4P13) (combine fine4P14 fine4P15))))
#print axioms fine4

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
