module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine8P0 : ∀ i < 512, Fine profile (65536+i) := by decide +kernel
private theorem fine8P1 : ∀ i < 512, Fine profile (66048+i) := by decide +kernel
private theorem fine8P2 : ∀ i < 512, Fine profile (66560+i) := by decide +kernel
private theorem fine8P3 : ∀ i < 512, Fine profile (67072+i) := by decide +kernel
private theorem fine8P4 : ∀ i < 512, Fine profile (67584+i) := by decide +kernel
private theorem fine8P5 : ∀ i < 512, Fine profile (68096+i) := by decide +kernel
private theorem fine8P6 : ∀ i < 512, Fine profile (68608+i) := by decide +kernel
private theorem fine8P7 : ∀ i < 512, Fine profile (69120+i) := by decide +kernel
private theorem fine8P8 : ∀ i < 512, Fine profile (69632+i) := by decide +kernel
private theorem fine8P9 : ∀ i < 512, Fine profile (70144+i) := by decide +kernel
private theorem fine8P10 : ∀ i < 512, Fine profile (70656+i) := by decide +kernel
private theorem fine8P11 : ∀ i < 512, Fine profile (71168+i) := by decide +kernel
private theorem fine8P12 : ∀ i < 512, Fine profile (71680+i) := by decide +kernel
private theorem fine8P13 : ∀ i < 512, Fine profile (72192+i) := by decide +kernel
private theorem fine8P14 : ∀ i < 512, Fine profile (72704+i) := by decide +kernel
private theorem fine8P15 : ∀ i < 512, Fine profile (73216+i) := by decide +kernel
theorem fine8 : ∀ i < 8192, Fine profile (65536+i) :=
  (combine (combine (combine (combine fine8P0 fine8P1) (combine fine8P2 fine8P3)) (combine (combine fine8P4 fine8P5) (combine fine8P6 fine8P7))) (combine (combine (combine fine8P8 fine8P9) (combine fine8P10 fine8P11)) (combine (combine fine8P12 fine8P13) (combine fine8P14 fine8P15))))
#print axioms fine8

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
