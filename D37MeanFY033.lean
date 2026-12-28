module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine33P0 : ∀ i < 512, Fine profile (270336+i) := by decide +kernel
private theorem fine33P1 : ∀ i < 512, Fine profile (270848+i) := by decide +kernel
private theorem fine33P2 : ∀ i < 512, Fine profile (271360+i) := by decide +kernel
private theorem fine33P3 : ∀ i < 512, Fine profile (271872+i) := by decide +kernel
private theorem fine33P4 : ∀ i < 512, Fine profile (272384+i) := by decide +kernel
private theorem fine33P5 : ∀ i < 512, Fine profile (272896+i) := by decide +kernel
private theorem fine33P6 : ∀ i < 512, Fine profile (273408+i) := by decide +kernel
private theorem fine33P7 : ∀ i < 512, Fine profile (273920+i) := by decide +kernel
private theorem fine33P8 : ∀ i < 512, Fine profile (274432+i) := by decide +kernel
private theorem fine33P9 : ∀ i < 512, Fine profile (274944+i) := by decide +kernel
private theorem fine33P10 : ∀ i < 512, Fine profile (275456+i) := by decide +kernel
private theorem fine33P11 : ∀ i < 512, Fine profile (275968+i) := by decide +kernel
private theorem fine33P12 : ∀ i < 512, Fine profile (276480+i) := by decide +kernel
private theorem fine33P13 : ∀ i < 512, Fine profile (276992+i) := by decide +kernel
private theorem fine33P14 : ∀ i < 512, Fine profile (277504+i) := by decide +kernel
private theorem fine33P15 : ∀ i < 512, Fine profile (278016+i) := by decide +kernel
theorem fine33 : ∀ i < 8192, Fine profile (270336+i) :=
  (combine (combine (combine (combine fine33P0 fine33P1) (combine fine33P2 fine33P3)) (combine (combine fine33P4 fine33P5) (combine fine33P6 fine33P7))) (combine (combine (combine fine33P8 fine33P9) (combine fine33P10 fine33P11)) (combine (combine fine33P12 fine33P13) (combine fine33P14 fine33P15))))
#print axioms fine33

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
