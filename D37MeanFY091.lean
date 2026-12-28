module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine91P0 : ∀ i < 512, Fine profile (745472+i) := by decide +kernel
private theorem fine91P1 : ∀ i < 512, Fine profile (745984+i) := by decide +kernel
private theorem fine91P2 : ∀ i < 512, Fine profile (746496+i) := by decide +kernel
private theorem fine91P3 : ∀ i < 512, Fine profile (747008+i) := by decide +kernel
private theorem fine91P4 : ∀ i < 512, Fine profile (747520+i) := by decide +kernel
private theorem fine91P5 : ∀ i < 512, Fine profile (748032+i) := by decide +kernel
private theorem fine91P6 : ∀ i < 512, Fine profile (748544+i) := by decide +kernel
private theorem fine91P7 : ∀ i < 512, Fine profile (749056+i) := by decide +kernel
private theorem fine91P8 : ∀ i < 512, Fine profile (749568+i) := by decide +kernel
private theorem fine91P9 : ∀ i < 512, Fine profile (750080+i) := by decide +kernel
private theorem fine91P10 : ∀ i < 512, Fine profile (750592+i) := by decide +kernel
private theorem fine91P11 : ∀ i < 512, Fine profile (751104+i) := by decide +kernel
private theorem fine91P12 : ∀ i < 512, Fine profile (751616+i) := by decide +kernel
private theorem fine91P13 : ∀ i < 512, Fine profile (752128+i) := by decide +kernel
private theorem fine91P14 : ∀ i < 512, Fine profile (752640+i) := by decide +kernel
private theorem fine91P15 : ∀ i < 512, Fine profile (753152+i) := by decide +kernel
theorem fine91 : ∀ i < 8192, Fine profile (745472+i) :=
  (combine (combine (combine (combine fine91P0 fine91P1) (combine fine91P2 fine91P3)) (combine (combine fine91P4 fine91P5) (combine fine91P6 fine91P7))) (combine (combine (combine fine91P8 fine91P9) (combine fine91P10 fine91P11)) (combine (combine fine91P12 fine91P13) (combine fine91P14 fine91P15))))
#print axioms fine91

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
