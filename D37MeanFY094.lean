module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine94P0 : ∀ i < 512, Fine profile (770048+i) := by decide +kernel
private theorem fine94P1 : ∀ i < 512, Fine profile (770560+i) := by decide +kernel
private theorem fine94P2 : ∀ i < 512, Fine profile (771072+i) := by decide +kernel
private theorem fine94P3 : ∀ i < 512, Fine profile (771584+i) := by decide +kernel
private theorem fine94P4 : ∀ i < 512, Fine profile (772096+i) := by decide +kernel
private theorem fine94P5 : ∀ i < 512, Fine profile (772608+i) := by decide +kernel
private theorem fine94P6 : ∀ i < 512, Fine profile (773120+i) := by decide +kernel
private theorem fine94P7 : ∀ i < 512, Fine profile (773632+i) := by decide +kernel
private theorem fine94P8 : ∀ i < 512, Fine profile (774144+i) := by decide +kernel
private theorem fine94P9 : ∀ i < 512, Fine profile (774656+i) := by decide +kernel
private theorem fine94P10 : ∀ i < 512, Fine profile (775168+i) := by decide +kernel
private theorem fine94P11 : ∀ i < 512, Fine profile (775680+i) := by decide +kernel
private theorem fine94P12 : ∀ i < 512, Fine profile (776192+i) := by decide +kernel
private theorem fine94P13 : ∀ i < 512, Fine profile (776704+i) := by decide +kernel
private theorem fine94P14 : ∀ i < 512, Fine profile (777216+i) := by decide +kernel
private theorem fine94P15 : ∀ i < 512, Fine profile (777728+i) := by decide +kernel
theorem fine94 : ∀ i < 8192, Fine profile (770048+i) :=
  (combine (combine (combine (combine fine94P0 fine94P1) (combine fine94P2 fine94P3)) (combine (combine fine94P4 fine94P5) (combine fine94P6 fine94P7))) (combine (combine (combine fine94P8 fine94P9) (combine fine94P10 fine94P11)) (combine (combine fine94P12 fine94P13) (combine fine94P14 fine94P15))))
#print axioms fine94

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
