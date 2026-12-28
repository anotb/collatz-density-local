module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine20P0 : ∀ i < 512, Fine profile (163840+i) := by decide +kernel
private theorem fine20P1 : ∀ i < 512, Fine profile (164352+i) := by decide +kernel
private theorem fine20P2 : ∀ i < 512, Fine profile (164864+i) := by decide +kernel
private theorem fine20P3 : ∀ i < 512, Fine profile (165376+i) := by decide +kernel
private theorem fine20P4 : ∀ i < 512, Fine profile (165888+i) := by decide +kernel
private theorem fine20P5 : ∀ i < 512, Fine profile (166400+i) := by decide +kernel
private theorem fine20P6 : ∀ i < 512, Fine profile (166912+i) := by decide +kernel
private theorem fine20P7 : ∀ i < 512, Fine profile (167424+i) := by decide +kernel
private theorem fine20P8 : ∀ i < 512, Fine profile (167936+i) := by decide +kernel
private theorem fine20P9 : ∀ i < 512, Fine profile (168448+i) := by decide +kernel
private theorem fine20P10 : ∀ i < 512, Fine profile (168960+i) := by decide +kernel
private theorem fine20P11 : ∀ i < 512, Fine profile (169472+i) := by decide +kernel
private theorem fine20P12 : ∀ i < 512, Fine profile (169984+i) := by decide +kernel
private theorem fine20P13 : ∀ i < 512, Fine profile (170496+i) := by decide +kernel
private theorem fine20P14 : ∀ i < 512, Fine profile (171008+i) := by decide +kernel
private theorem fine20P15 : ∀ i < 512, Fine profile (171520+i) := by decide +kernel
theorem fine20 : ∀ i < 8192, Fine profile (163840+i) :=
  (combine (combine (combine (combine fine20P0 fine20P1) (combine fine20P2 fine20P3)) (combine (combine fine20P4 fine20P5) (combine fine20P6 fine20P7))) (combine (combine (combine fine20P8 fine20P9) (combine fine20P10 fine20P11)) (combine (combine fine20P12 fine20P13) (combine fine20P14 fine20P15))))
#print axioms fine20

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
