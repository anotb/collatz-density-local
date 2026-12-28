module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine10P0 : ∀ i < 512, Fine profile (81920+i) := by decide +kernel
private theorem fine10P1 : ∀ i < 512, Fine profile (82432+i) := by decide +kernel
private theorem fine10P2 : ∀ i < 512, Fine profile (82944+i) := by decide +kernel
private theorem fine10P3 : ∀ i < 512, Fine profile (83456+i) := by decide +kernel
private theorem fine10P4 : ∀ i < 512, Fine profile (83968+i) := by decide +kernel
private theorem fine10P5 : ∀ i < 512, Fine profile (84480+i) := by decide +kernel
private theorem fine10P6 : ∀ i < 512, Fine profile (84992+i) := by decide +kernel
private theorem fine10P7 : ∀ i < 512, Fine profile (85504+i) := by decide +kernel
private theorem fine10P8 : ∀ i < 512, Fine profile (86016+i) := by decide +kernel
private theorem fine10P9 : ∀ i < 512, Fine profile (86528+i) := by decide +kernel
private theorem fine10P10 : ∀ i < 512, Fine profile (87040+i) := by decide +kernel
private theorem fine10P11 : ∀ i < 512, Fine profile (87552+i) := by decide +kernel
private theorem fine10P12 : ∀ i < 512, Fine profile (88064+i) := by decide +kernel
private theorem fine10P13 : ∀ i < 512, Fine profile (88576+i) := by decide +kernel
private theorem fine10P14 : ∀ i < 512, Fine profile (89088+i) := by decide +kernel
private theorem fine10P15 : ∀ i < 512, Fine profile (89600+i) := by decide +kernel
theorem fine10 : ∀ i < 8192, Fine profile (81920+i) :=
  (combine (combine (combine (combine fine10P0 fine10P1) (combine fine10P2 fine10P3)) (combine (combine fine10P4 fine10P5) (combine fine10P6 fine10P7))) (combine (combine (combine fine10P8 fine10P9) (combine fine10P10 fine10P11)) (combine (combine fine10P12 fine10P13) (combine fine10P14 fine10P15))))
#print axioms fine10

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
