module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine44P0 : ∀ i < 512, Fine profile (360448+i) := by decide +kernel
private theorem fine44P1 : ∀ i < 512, Fine profile (360960+i) := by decide +kernel
private theorem fine44P2 : ∀ i < 512, Fine profile (361472+i) := by decide +kernel
private theorem fine44P3 : ∀ i < 512, Fine profile (361984+i) := by decide +kernel
private theorem fine44P4 : ∀ i < 512, Fine profile (362496+i) := by decide +kernel
private theorem fine44P5 : ∀ i < 512, Fine profile (363008+i) := by decide +kernel
private theorem fine44P6 : ∀ i < 512, Fine profile (363520+i) := by decide +kernel
private theorem fine44P7 : ∀ i < 512, Fine profile (364032+i) := by decide +kernel
private theorem fine44P8 : ∀ i < 512, Fine profile (364544+i) := by decide +kernel
private theorem fine44P9 : ∀ i < 512, Fine profile (365056+i) := by decide +kernel
private theorem fine44P10 : ∀ i < 512, Fine profile (365568+i) := by decide +kernel
private theorem fine44P11 : ∀ i < 512, Fine profile (366080+i) := by decide +kernel
private theorem fine44P12 : ∀ i < 512, Fine profile (366592+i) := by decide +kernel
private theorem fine44P13 : ∀ i < 512, Fine profile (367104+i) := by decide +kernel
private theorem fine44P14 : ∀ i < 512, Fine profile (367616+i) := by decide +kernel
private theorem fine44P15 : ∀ i < 512, Fine profile (368128+i) := by decide +kernel
theorem fine44 : ∀ i < 8192, Fine profile (360448+i) :=
  (combine (combine (combine (combine fine44P0 fine44P1) (combine fine44P2 fine44P3)) (combine (combine fine44P4 fine44P5) (combine fine44P6 fine44P7))) (combine (combine (combine fine44P8 fine44P9) (combine fine44P10 fine44P11)) (combine (combine fine44P12 fine44P13) (combine fine44P14 fine44P15))))
#print axioms fine44

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
