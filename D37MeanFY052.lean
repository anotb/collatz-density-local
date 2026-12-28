module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine52P0 : ∀ i < 512, Fine profile (425984+i) := by decide +kernel
private theorem fine52P1 : ∀ i < 512, Fine profile (426496+i) := by decide +kernel
private theorem fine52P2 : ∀ i < 512, Fine profile (427008+i) := by decide +kernel
private theorem fine52P3 : ∀ i < 512, Fine profile (427520+i) := by decide +kernel
private theorem fine52P4 : ∀ i < 512, Fine profile (428032+i) := by decide +kernel
private theorem fine52P5 : ∀ i < 512, Fine profile (428544+i) := by decide +kernel
private theorem fine52P6 : ∀ i < 512, Fine profile (429056+i) := by decide +kernel
private theorem fine52P7 : ∀ i < 512, Fine profile (429568+i) := by decide +kernel
private theorem fine52P8 : ∀ i < 512, Fine profile (430080+i) := by decide +kernel
private theorem fine52P9 : ∀ i < 512, Fine profile (430592+i) := by decide +kernel
private theorem fine52P10 : ∀ i < 512, Fine profile (431104+i) := by decide +kernel
private theorem fine52P11 : ∀ i < 512, Fine profile (431616+i) := by decide +kernel
private theorem fine52P12 : ∀ i < 512, Fine profile (432128+i) := by decide +kernel
private theorem fine52P13 : ∀ i < 512, Fine profile (432640+i) := by decide +kernel
private theorem fine52P14 : ∀ i < 512, Fine profile (433152+i) := by decide +kernel
private theorem fine52P15 : ∀ i < 512, Fine profile (433664+i) := by decide +kernel
theorem fine52 : ∀ i < 8192, Fine profile (425984+i) :=
  (combine (combine (combine (combine fine52P0 fine52P1) (combine fine52P2 fine52P3)) (combine (combine fine52P4 fine52P5) (combine fine52P6 fine52P7))) (combine (combine (combine fine52P8 fine52P9) (combine fine52P10 fine52P11)) (combine (combine fine52P12 fine52P13) (combine fine52P14 fine52P15))))
#print axioms fine52

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
