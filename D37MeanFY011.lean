module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine11P0 : ∀ i < 512, Fine profile (90112+i) := by decide +kernel
private theorem fine11P1 : ∀ i < 512, Fine profile (90624+i) := by decide +kernel
private theorem fine11P2 : ∀ i < 512, Fine profile (91136+i) := by decide +kernel
private theorem fine11P3 : ∀ i < 512, Fine profile (91648+i) := by decide +kernel
private theorem fine11P4 : ∀ i < 512, Fine profile (92160+i) := by decide +kernel
private theorem fine11P5 : ∀ i < 512, Fine profile (92672+i) := by decide +kernel
private theorem fine11P6 : ∀ i < 512, Fine profile (93184+i) := by decide +kernel
private theorem fine11P7 : ∀ i < 512, Fine profile (93696+i) := by decide +kernel
private theorem fine11P8 : ∀ i < 512, Fine profile (94208+i) := by decide +kernel
private theorem fine11P9 : ∀ i < 512, Fine profile (94720+i) := by decide +kernel
private theorem fine11P10 : ∀ i < 512, Fine profile (95232+i) := by decide +kernel
private theorem fine11P11 : ∀ i < 512, Fine profile (95744+i) := by decide +kernel
private theorem fine11P12 : ∀ i < 512, Fine profile (96256+i) := by decide +kernel
private theorem fine11P13 : ∀ i < 512, Fine profile (96768+i) := by decide +kernel
private theorem fine11P14 : ∀ i < 512, Fine profile (97280+i) := by decide +kernel
private theorem fine11P15 : ∀ i < 512, Fine profile (97792+i) := by decide +kernel
theorem fine11 : ∀ i < 8192, Fine profile (90112+i) :=
  (combine (combine (combine (combine fine11P0 fine11P1) (combine fine11P2 fine11P3)) (combine (combine fine11P4 fine11P5) (combine fine11P6 fine11P7))) (combine (combine (combine fine11P8 fine11P9) (combine fine11P10 fine11P11)) (combine (combine fine11P12 fine11P13) (combine fine11P14 fine11P15))))
#print axioms fine11

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
