module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine54P0 : ∀ i < 512, Fine profile (442368+i) := by decide +kernel
private theorem fine54P1 : ∀ i < 512, Fine profile (442880+i) := by decide +kernel
private theorem fine54P2 : ∀ i < 512, Fine profile (443392+i) := by decide +kernel
private theorem fine54P3 : ∀ i < 512, Fine profile (443904+i) := by decide +kernel
private theorem fine54P4 : ∀ i < 512, Fine profile (444416+i) := by decide +kernel
private theorem fine54P5 : ∀ i < 512, Fine profile (444928+i) := by decide +kernel
private theorem fine54P6 : ∀ i < 512, Fine profile (445440+i) := by decide +kernel
private theorem fine54P7 : ∀ i < 512, Fine profile (445952+i) := by decide +kernel
private theorem fine54P8 : ∀ i < 512, Fine profile (446464+i) := by decide +kernel
private theorem fine54P9 : ∀ i < 512, Fine profile (446976+i) := by decide +kernel
private theorem fine54P10 : ∀ i < 512, Fine profile (447488+i) := by decide +kernel
private theorem fine54P11 : ∀ i < 512, Fine profile (448000+i) := by decide +kernel
private theorem fine54P12 : ∀ i < 512, Fine profile (448512+i) := by decide +kernel
private theorem fine54P13 : ∀ i < 512, Fine profile (449024+i) := by decide +kernel
private theorem fine54P14 : ∀ i < 512, Fine profile (449536+i) := by decide +kernel
private theorem fine54P15 : ∀ i < 512, Fine profile (450048+i) := by decide +kernel
theorem fine54 : ∀ i < 8192, Fine profile (442368+i) :=
  (combine (combine (combine (combine fine54P0 fine54P1) (combine fine54P2 fine54P3)) (combine (combine fine54P4 fine54P5) (combine fine54P6 fine54P7))) (combine (combine (combine fine54P8 fine54P9) (combine fine54P10 fine54P11)) (combine (combine fine54P12 fine54P13) (combine fine54P14 fine54P15))))
#print axioms fine54

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
