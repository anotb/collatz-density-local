module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine83P0 : ∀ i < 512, Fine profile (679936+i) := by decide +kernel
private theorem fine83P1 : ∀ i < 512, Fine profile (680448+i) := by decide +kernel
private theorem fine83P2 : ∀ i < 512, Fine profile (680960+i) := by decide +kernel
private theorem fine83P3 : ∀ i < 512, Fine profile (681472+i) := by decide +kernel
private theorem fine83P4 : ∀ i < 512, Fine profile (681984+i) := by decide +kernel
private theorem fine83P5 : ∀ i < 512, Fine profile (682496+i) := by decide +kernel
private theorem fine83P6 : ∀ i < 512, Fine profile (683008+i) := by decide +kernel
private theorem fine83P7 : ∀ i < 512, Fine profile (683520+i) := by decide +kernel
private theorem fine83P8 : ∀ i < 512, Fine profile (684032+i) := by decide +kernel
private theorem fine83P9 : ∀ i < 512, Fine profile (684544+i) := by decide +kernel
private theorem fine83P10 : ∀ i < 512, Fine profile (685056+i) := by decide +kernel
private theorem fine83P11 : ∀ i < 512, Fine profile (685568+i) := by decide +kernel
private theorem fine83P12 : ∀ i < 512, Fine profile (686080+i) := by decide +kernel
private theorem fine83P13 : ∀ i < 512, Fine profile (686592+i) := by decide +kernel
private theorem fine83P14 : ∀ i < 512, Fine profile (687104+i) := by decide +kernel
private theorem fine83P15 : ∀ i < 512, Fine profile (687616+i) := by decide +kernel
theorem fine83 : ∀ i < 8192, Fine profile (679936+i) :=
  (combine (combine (combine (combine fine83P0 fine83P1) (combine fine83P2 fine83P3)) (combine (combine fine83P4 fine83P5) (combine fine83P6 fine83P7))) (combine (combine (combine fine83P8 fine83P9) (combine fine83P10 fine83P11)) (combine (combine fine83P12 fine83P13) (combine fine83P14 fine83P15))))
#print axioms fine83

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
