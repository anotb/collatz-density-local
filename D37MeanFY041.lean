module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine41P0 : ∀ i < 512, Fine profile (335872+i) := by decide +kernel
private theorem fine41P1 : ∀ i < 512, Fine profile (336384+i) := by decide +kernel
private theorem fine41P2 : ∀ i < 512, Fine profile (336896+i) := by decide +kernel
private theorem fine41P3 : ∀ i < 512, Fine profile (337408+i) := by decide +kernel
private theorem fine41P4 : ∀ i < 512, Fine profile (337920+i) := by decide +kernel
private theorem fine41P5 : ∀ i < 512, Fine profile (338432+i) := by decide +kernel
private theorem fine41P6 : ∀ i < 512, Fine profile (338944+i) := by decide +kernel
private theorem fine41P7 : ∀ i < 512, Fine profile (339456+i) := by decide +kernel
private theorem fine41P8 : ∀ i < 512, Fine profile (339968+i) := by decide +kernel
private theorem fine41P9 : ∀ i < 512, Fine profile (340480+i) := by decide +kernel
private theorem fine41P10 : ∀ i < 512, Fine profile (340992+i) := by decide +kernel
private theorem fine41P11 : ∀ i < 512, Fine profile (341504+i) := by decide +kernel
private theorem fine41P12 : ∀ i < 512, Fine profile (342016+i) := by decide +kernel
private theorem fine41P13 : ∀ i < 512, Fine profile (342528+i) := by decide +kernel
private theorem fine41P14 : ∀ i < 512, Fine profile (343040+i) := by decide +kernel
private theorem fine41P15 : ∀ i < 512, Fine profile (343552+i) := by decide +kernel
theorem fine41 : ∀ i < 8192, Fine profile (335872+i) :=
  (combine (combine (combine (combine fine41P0 fine41P1) (combine fine41P2 fine41P3)) (combine (combine fine41P4 fine41P5) (combine fine41P6 fine41P7))) (combine (combine (combine fine41P8 fine41P9) (combine fine41P10 fine41P11)) (combine (combine fine41P12 fine41P13) (combine fine41P14 fine41P15))))
#print axioms fine41

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
