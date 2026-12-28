module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine79P0 : ∀ i < 512, Fine profile (647168+i) := by decide +kernel
private theorem fine79P1 : ∀ i < 512, Fine profile (647680+i) := by decide +kernel
private theorem fine79P2 : ∀ i < 512, Fine profile (648192+i) := by decide +kernel
private theorem fine79P3 : ∀ i < 512, Fine profile (648704+i) := by decide +kernel
private theorem fine79P4 : ∀ i < 512, Fine profile (649216+i) := by decide +kernel
private theorem fine79P5 : ∀ i < 512, Fine profile (649728+i) := by decide +kernel
private theorem fine79P6 : ∀ i < 512, Fine profile (650240+i) := by decide +kernel
private theorem fine79P7 : ∀ i < 512, Fine profile (650752+i) := by decide +kernel
private theorem fine79P8 : ∀ i < 512, Fine profile (651264+i) := by decide +kernel
private theorem fine79P9 : ∀ i < 512, Fine profile (651776+i) := by decide +kernel
private theorem fine79P10 : ∀ i < 512, Fine profile (652288+i) := by decide +kernel
private theorem fine79P11 : ∀ i < 512, Fine profile (652800+i) := by decide +kernel
private theorem fine79P12 : ∀ i < 512, Fine profile (653312+i) := by decide +kernel
private theorem fine79P13 : ∀ i < 512, Fine profile (653824+i) := by decide +kernel
private theorem fine79P14 : ∀ i < 512, Fine profile (654336+i) := by decide +kernel
private theorem fine79P15 : ∀ i < 512, Fine profile (654848+i) := by decide +kernel
theorem fine79 : ∀ i < 8192, Fine profile (647168+i) :=
  (combine (combine (combine (combine fine79P0 fine79P1) (combine fine79P2 fine79P3)) (combine (combine fine79P4 fine79P5) (combine fine79P6 fine79P7))) (combine (combine (combine fine79P8 fine79P9) (combine fine79P10 fine79P11)) (combine (combine fine79P12 fine79P13) (combine fine79P14 fine79P15))))
#print axioms fine79

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
