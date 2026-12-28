module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine60P0 : ∀ i < 512, Fine profile (491520+i) := by decide +kernel
private theorem fine60P1 : ∀ i < 512, Fine profile (492032+i) := by decide +kernel
private theorem fine60P2 : ∀ i < 512, Fine profile (492544+i) := by decide +kernel
private theorem fine60P3 : ∀ i < 512, Fine profile (493056+i) := by decide +kernel
private theorem fine60P4 : ∀ i < 512, Fine profile (493568+i) := by decide +kernel
private theorem fine60P5 : ∀ i < 512, Fine profile (494080+i) := by decide +kernel
private theorem fine60P6 : ∀ i < 512, Fine profile (494592+i) := by decide +kernel
private theorem fine60P7 : ∀ i < 512, Fine profile (495104+i) := by decide +kernel
private theorem fine60P8 : ∀ i < 512, Fine profile (495616+i) := by decide +kernel
private theorem fine60P9 : ∀ i < 512, Fine profile (496128+i) := by decide +kernel
private theorem fine60P10 : ∀ i < 512, Fine profile (496640+i) := by decide +kernel
private theorem fine60P11 : ∀ i < 512, Fine profile (497152+i) := by decide +kernel
private theorem fine60P12 : ∀ i < 512, Fine profile (497664+i) := by decide +kernel
private theorem fine60P13 : ∀ i < 512, Fine profile (498176+i) := by decide +kernel
private theorem fine60P14 : ∀ i < 512, Fine profile (498688+i) := by decide +kernel
private theorem fine60P15 : ∀ i < 512, Fine profile (499200+i) := by decide +kernel
theorem fine60 : ∀ i < 8192, Fine profile (491520+i) :=
  (combine (combine (combine (combine fine60P0 fine60P1) (combine fine60P2 fine60P3)) (combine (combine fine60P4 fine60P5) (combine fine60P6 fine60P7))) (combine (combine (combine fine60P8 fine60P9) (combine fine60P10 fine60P11)) (combine (combine fine60P12 fine60P13) (combine fine60P14 fine60P15))))
#print axioms fine60

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
