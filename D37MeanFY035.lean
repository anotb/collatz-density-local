module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine35P0 : ∀ i < 512, Fine profile (286720+i) := by decide +kernel
private theorem fine35P1 : ∀ i < 512, Fine profile (287232+i) := by decide +kernel
private theorem fine35P2 : ∀ i < 512, Fine profile (287744+i) := by decide +kernel
private theorem fine35P3 : ∀ i < 512, Fine profile (288256+i) := by decide +kernel
private theorem fine35P4 : ∀ i < 512, Fine profile (288768+i) := by decide +kernel
private theorem fine35P5 : ∀ i < 512, Fine profile (289280+i) := by decide +kernel
private theorem fine35P6 : ∀ i < 512, Fine profile (289792+i) := by decide +kernel
private theorem fine35P7 : ∀ i < 512, Fine profile (290304+i) := by decide +kernel
private theorem fine35P8 : ∀ i < 512, Fine profile (290816+i) := by decide +kernel
private theorem fine35P9 : ∀ i < 512, Fine profile (291328+i) := by decide +kernel
private theorem fine35P10 : ∀ i < 512, Fine profile (291840+i) := by decide +kernel
private theorem fine35P11 : ∀ i < 512, Fine profile (292352+i) := by decide +kernel
private theorem fine35P12 : ∀ i < 512, Fine profile (292864+i) := by decide +kernel
private theorem fine35P13 : ∀ i < 512, Fine profile (293376+i) := by decide +kernel
private theorem fine35P14 : ∀ i < 512, Fine profile (293888+i) := by decide +kernel
private theorem fine35P15 : ∀ i < 512, Fine profile (294400+i) := by decide +kernel
theorem fine35 : ∀ i < 8192, Fine profile (286720+i) :=
  (combine (combine (combine (combine fine35P0 fine35P1) (combine fine35P2 fine35P3)) (combine (combine fine35P4 fine35P5) (combine fine35P6 fine35P7))) (combine (combine (combine fine35P8 fine35P9) (combine fine35P10 fine35P11)) (combine (combine fine35P12 fine35P13) (combine fine35P14 fine35P15))))
#print axioms fine35

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
