module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine70P0 : ∀ i < 512, Fine profile (573440+i) := by decide +kernel
private theorem fine70P1 : ∀ i < 512, Fine profile (573952+i) := by decide +kernel
private theorem fine70P2 : ∀ i < 512, Fine profile (574464+i) := by decide +kernel
private theorem fine70P3 : ∀ i < 512, Fine profile (574976+i) := by decide +kernel
private theorem fine70P4 : ∀ i < 512, Fine profile (575488+i) := by decide +kernel
private theorem fine70P5 : ∀ i < 512, Fine profile (576000+i) := by decide +kernel
private theorem fine70P6 : ∀ i < 512, Fine profile (576512+i) := by decide +kernel
private theorem fine70P7 : ∀ i < 512, Fine profile (577024+i) := by decide +kernel
private theorem fine70P8 : ∀ i < 512, Fine profile (577536+i) := by decide +kernel
private theorem fine70P9 : ∀ i < 512, Fine profile (578048+i) := by decide +kernel
private theorem fine70P10 : ∀ i < 512, Fine profile (578560+i) := by decide +kernel
private theorem fine70P11 : ∀ i < 512, Fine profile (579072+i) := by decide +kernel
private theorem fine70P12 : ∀ i < 512, Fine profile (579584+i) := by decide +kernel
private theorem fine70P13 : ∀ i < 512, Fine profile (580096+i) := by decide +kernel
private theorem fine70P14 : ∀ i < 512, Fine profile (580608+i) := by decide +kernel
private theorem fine70P15 : ∀ i < 512, Fine profile (581120+i) := by decide +kernel
theorem fine70 : ∀ i < 8192, Fine profile (573440+i) :=
  (combine (combine (combine (combine fine70P0 fine70P1) (combine fine70P2 fine70P3)) (combine (combine fine70P4 fine70P5) (combine fine70P6 fine70P7))) (combine (combine (combine fine70P8 fine70P9) (combine fine70P10 fine70P11)) (combine (combine fine70P12 fine70P13) (combine fine70P14 fine70P15))))
#print axioms fine70

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
