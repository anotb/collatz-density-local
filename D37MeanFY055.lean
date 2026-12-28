module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine55P0 : ∀ i < 512, Fine profile (450560+i) := by decide +kernel
private theorem fine55P1 : ∀ i < 512, Fine profile (451072+i) := by decide +kernel
private theorem fine55P2 : ∀ i < 512, Fine profile (451584+i) := by decide +kernel
private theorem fine55P3 : ∀ i < 512, Fine profile (452096+i) := by decide +kernel
private theorem fine55P4 : ∀ i < 512, Fine profile (452608+i) := by decide +kernel
private theorem fine55P5 : ∀ i < 512, Fine profile (453120+i) := by decide +kernel
private theorem fine55P6 : ∀ i < 512, Fine profile (453632+i) := by decide +kernel
private theorem fine55P7 : ∀ i < 512, Fine profile (454144+i) := by decide +kernel
private theorem fine55P8 : ∀ i < 512, Fine profile (454656+i) := by decide +kernel
private theorem fine55P9 : ∀ i < 512, Fine profile (455168+i) := by decide +kernel
private theorem fine55P10 : ∀ i < 512, Fine profile (455680+i) := by decide +kernel
private theorem fine55P11 : ∀ i < 512, Fine profile (456192+i) := by decide +kernel
private theorem fine55P12 : ∀ i < 512, Fine profile (456704+i) := by decide +kernel
private theorem fine55P13 : ∀ i < 512, Fine profile (457216+i) := by decide +kernel
private theorem fine55P14 : ∀ i < 512, Fine profile (457728+i) := by decide +kernel
private theorem fine55P15 : ∀ i < 512, Fine profile (458240+i) := by decide +kernel
theorem fine55 : ∀ i < 8192, Fine profile (450560+i) :=
  (combine (combine (combine (combine fine55P0 fine55P1) (combine fine55P2 fine55P3)) (combine (combine fine55P4 fine55P5) (combine fine55P6 fine55P7))) (combine (combine (combine fine55P8 fine55P9) (combine fine55P10 fine55P11)) (combine (combine fine55P12 fine55P13) (combine fine55P14 fine55P15))))
#print axioms fine55

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
