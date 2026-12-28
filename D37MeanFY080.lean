module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine80P0 : ∀ i < 512, Fine profile (655360+i) := by decide +kernel
private theorem fine80P1 : ∀ i < 512, Fine profile (655872+i) := by decide +kernel
private theorem fine80P2 : ∀ i < 512, Fine profile (656384+i) := by decide +kernel
private theorem fine80P3 : ∀ i < 512, Fine profile (656896+i) := by decide +kernel
private theorem fine80P4 : ∀ i < 512, Fine profile (657408+i) := by decide +kernel
private theorem fine80P5 : ∀ i < 512, Fine profile (657920+i) := by decide +kernel
private theorem fine80P6 : ∀ i < 512, Fine profile (658432+i) := by decide +kernel
private theorem fine80P7 : ∀ i < 512, Fine profile (658944+i) := by decide +kernel
private theorem fine80P8 : ∀ i < 512, Fine profile (659456+i) := by decide +kernel
private theorem fine80P9 : ∀ i < 512, Fine profile (659968+i) := by decide +kernel
private theorem fine80P10 : ∀ i < 512, Fine profile (660480+i) := by decide +kernel
private theorem fine80P11 : ∀ i < 512, Fine profile (660992+i) := by decide +kernel
private theorem fine80P12 : ∀ i < 512, Fine profile (661504+i) := by decide +kernel
private theorem fine80P13 : ∀ i < 512, Fine profile (662016+i) := by decide +kernel
private theorem fine80P14 : ∀ i < 512, Fine profile (662528+i) := by decide +kernel
private theorem fine80P15 : ∀ i < 512, Fine profile (663040+i) := by decide +kernel
theorem fine80 : ∀ i < 8192, Fine profile (655360+i) :=
  (combine (combine (combine (combine fine80P0 fine80P1) (combine fine80P2 fine80P3)) (combine (combine fine80P4 fine80P5) (combine fine80P6 fine80P7))) (combine (combine (combine fine80P8 fine80P9) (combine fine80P10 fine80P11)) (combine (combine fine80P12 fine80P13) (combine fine80P14 fine80P15))))
#print axioms fine80

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
