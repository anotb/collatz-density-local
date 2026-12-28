module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine47P0 : ∀ i < 512, Fine profile (385024+i) := by decide +kernel
private theorem fine47P1 : ∀ i < 512, Fine profile (385536+i) := by decide +kernel
private theorem fine47P2 : ∀ i < 512, Fine profile (386048+i) := by decide +kernel
private theorem fine47P3 : ∀ i < 512, Fine profile (386560+i) := by decide +kernel
private theorem fine47P4 : ∀ i < 512, Fine profile (387072+i) := by decide +kernel
private theorem fine47P5 : ∀ i < 512, Fine profile (387584+i) := by decide +kernel
private theorem fine47P6 : ∀ i < 512, Fine profile (388096+i) := by decide +kernel
private theorem fine47P7 : ∀ i < 512, Fine profile (388608+i) := by decide +kernel
private theorem fine47P8 : ∀ i < 512, Fine profile (389120+i) := by decide +kernel
private theorem fine47P9 : ∀ i < 512, Fine profile (389632+i) := by decide +kernel
private theorem fine47P10 : ∀ i < 512, Fine profile (390144+i) := by decide +kernel
private theorem fine47P11 : ∀ i < 512, Fine profile (390656+i) := by decide +kernel
private theorem fine47P12 : ∀ i < 512, Fine profile (391168+i) := by decide +kernel
private theorem fine47P13 : ∀ i < 512, Fine profile (391680+i) := by decide +kernel
private theorem fine47P14 : ∀ i < 512, Fine profile (392192+i) := by decide +kernel
private theorem fine47P15 : ∀ i < 512, Fine profile (392704+i) := by decide +kernel
theorem fine47 : ∀ i < 8192, Fine profile (385024+i) :=
  (combine (combine (combine (combine fine47P0 fine47P1) (combine fine47P2 fine47P3)) (combine (combine fine47P4 fine47P5) (combine fine47P6 fine47P7))) (combine (combine (combine fine47P8 fine47P9) (combine fine47P10 fine47P11)) (combine (combine fine47P12 fine47P13) (combine fine47P14 fine47P15))))
#print axioms fine47

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
