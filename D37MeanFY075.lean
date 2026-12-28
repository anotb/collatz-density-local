module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine75P0 : ∀ i < 512, Fine profile (614400+i) := by decide +kernel
private theorem fine75P1 : ∀ i < 512, Fine profile (614912+i) := by decide +kernel
private theorem fine75P2 : ∀ i < 512, Fine profile (615424+i) := by decide +kernel
private theorem fine75P3 : ∀ i < 512, Fine profile (615936+i) := by decide +kernel
private theorem fine75P4 : ∀ i < 512, Fine profile (616448+i) := by decide +kernel
private theorem fine75P5 : ∀ i < 512, Fine profile (616960+i) := by decide +kernel
private theorem fine75P6 : ∀ i < 512, Fine profile (617472+i) := by decide +kernel
private theorem fine75P7 : ∀ i < 512, Fine profile (617984+i) := by decide +kernel
private theorem fine75P8 : ∀ i < 512, Fine profile (618496+i) := by decide +kernel
private theorem fine75P9 : ∀ i < 512, Fine profile (619008+i) := by decide +kernel
private theorem fine75P10 : ∀ i < 512, Fine profile (619520+i) := by decide +kernel
private theorem fine75P11 : ∀ i < 512, Fine profile (620032+i) := by decide +kernel
private theorem fine75P12 : ∀ i < 512, Fine profile (620544+i) := by decide +kernel
private theorem fine75P13 : ∀ i < 512, Fine profile (621056+i) := by decide +kernel
private theorem fine75P14 : ∀ i < 512, Fine profile (621568+i) := by decide +kernel
private theorem fine75P15 : ∀ i < 512, Fine profile (622080+i) := by decide +kernel
theorem fine75 : ∀ i < 8192, Fine profile (614400+i) :=
  (combine (combine (combine (combine fine75P0 fine75P1) (combine fine75P2 fine75P3)) (combine (combine fine75P4 fine75P5) (combine fine75P6 fine75P7))) (combine (combine (combine fine75P8 fine75P9) (combine fine75P10 fine75P11)) (combine (combine fine75P12 fine75P13) (combine fine75P14 fine75P15))))
#print axioms fine75

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
