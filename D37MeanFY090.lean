module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine90P0 : ∀ i < 512, Fine profile (737280+i) := by decide +kernel
private theorem fine90P1 : ∀ i < 512, Fine profile (737792+i) := by decide +kernel
private theorem fine90P2 : ∀ i < 512, Fine profile (738304+i) := by decide +kernel
private theorem fine90P3 : ∀ i < 512, Fine profile (738816+i) := by decide +kernel
private theorem fine90P4 : ∀ i < 512, Fine profile (739328+i) := by decide +kernel
private theorem fine90P5 : ∀ i < 512, Fine profile (739840+i) := by decide +kernel
private theorem fine90P6 : ∀ i < 512, Fine profile (740352+i) := by decide +kernel
private theorem fine90P7 : ∀ i < 512, Fine profile (740864+i) := by decide +kernel
private theorem fine90P8 : ∀ i < 512, Fine profile (741376+i) := by decide +kernel
private theorem fine90P9 : ∀ i < 512, Fine profile (741888+i) := by decide +kernel
private theorem fine90P10 : ∀ i < 512, Fine profile (742400+i) := by decide +kernel
private theorem fine90P11 : ∀ i < 512, Fine profile (742912+i) := by decide +kernel
private theorem fine90P12 : ∀ i < 512, Fine profile (743424+i) := by decide +kernel
private theorem fine90P13 : ∀ i < 512, Fine profile (743936+i) := by decide +kernel
private theorem fine90P14 : ∀ i < 512, Fine profile (744448+i) := by decide +kernel
private theorem fine90P15 : ∀ i < 512, Fine profile (744960+i) := by decide +kernel
theorem fine90 : ∀ i < 8192, Fine profile (737280+i) :=
  (combine (combine (combine (combine fine90P0 fine90P1) (combine fine90P2 fine90P3)) (combine (combine fine90P4 fine90P5) (combine fine90P6 fine90P7))) (combine (combine (combine fine90P8 fine90P9) (combine fine90P10 fine90P11)) (combine (combine fine90P12 fine90P13) (combine fine90P14 fine90P15))))
#print axioms fine90

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
