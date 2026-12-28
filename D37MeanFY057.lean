module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine57P0 : ∀ i < 512, Fine profile (466944+i) := by decide +kernel
private theorem fine57P1 : ∀ i < 512, Fine profile (467456+i) := by decide +kernel
private theorem fine57P2 : ∀ i < 512, Fine profile (467968+i) := by decide +kernel
private theorem fine57P3 : ∀ i < 512, Fine profile (468480+i) := by decide +kernel
private theorem fine57P4 : ∀ i < 512, Fine profile (468992+i) := by decide +kernel
private theorem fine57P5 : ∀ i < 512, Fine profile (469504+i) := by decide +kernel
private theorem fine57P6 : ∀ i < 512, Fine profile (470016+i) := by decide +kernel
private theorem fine57P7 : ∀ i < 512, Fine profile (470528+i) := by decide +kernel
private theorem fine57P8 : ∀ i < 512, Fine profile (471040+i) := by decide +kernel
private theorem fine57P9 : ∀ i < 512, Fine profile (471552+i) := by decide +kernel
private theorem fine57P10 : ∀ i < 512, Fine profile (472064+i) := by decide +kernel
private theorem fine57P11 : ∀ i < 512, Fine profile (472576+i) := by decide +kernel
private theorem fine57P12 : ∀ i < 512, Fine profile (473088+i) := by decide +kernel
private theorem fine57P13 : ∀ i < 512, Fine profile (473600+i) := by decide +kernel
private theorem fine57P14 : ∀ i < 512, Fine profile (474112+i) := by decide +kernel
private theorem fine57P15 : ∀ i < 512, Fine profile (474624+i) := by decide +kernel
theorem fine57 : ∀ i < 8192, Fine profile (466944+i) :=
  (combine (combine (combine (combine fine57P0 fine57P1) (combine fine57P2 fine57P3)) (combine (combine fine57P4 fine57P5) (combine fine57P6 fine57P7))) (combine (combine (combine fine57P8 fine57P9) (combine fine57P10 fine57P11)) (combine (combine fine57P12 fine57P13) (combine fine57P14 fine57P15))))
#print axioms fine57

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
