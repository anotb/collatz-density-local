module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine30P0 : ∀ i < 512, Fine profile (245760+i) := by decide +kernel
private theorem fine30P1 : ∀ i < 512, Fine profile (246272+i) := by decide +kernel
private theorem fine30P2 : ∀ i < 512, Fine profile (246784+i) := by decide +kernel
private theorem fine30P3 : ∀ i < 512, Fine profile (247296+i) := by decide +kernel
private theorem fine30P4 : ∀ i < 512, Fine profile (247808+i) := by decide +kernel
private theorem fine30P5 : ∀ i < 512, Fine profile (248320+i) := by decide +kernel
private theorem fine30P6 : ∀ i < 512, Fine profile (248832+i) := by decide +kernel
private theorem fine30P7 : ∀ i < 512, Fine profile (249344+i) := by decide +kernel
private theorem fine30P8 : ∀ i < 512, Fine profile (249856+i) := by decide +kernel
private theorem fine30P9 : ∀ i < 512, Fine profile (250368+i) := by decide +kernel
private theorem fine30P10 : ∀ i < 512, Fine profile (250880+i) := by decide +kernel
private theorem fine30P11 : ∀ i < 512, Fine profile (251392+i) := by decide +kernel
private theorem fine30P12 : ∀ i < 512, Fine profile (251904+i) := by decide +kernel
private theorem fine30P13 : ∀ i < 512, Fine profile (252416+i) := by decide +kernel
private theorem fine30P14 : ∀ i < 512, Fine profile (252928+i) := by decide +kernel
private theorem fine30P15 : ∀ i < 512, Fine profile (253440+i) := by decide +kernel
theorem fine30 : ∀ i < 8192, Fine profile (245760+i) :=
  (combine (combine (combine (combine fine30P0 fine30P1) (combine fine30P2 fine30P3)) (combine (combine fine30P4 fine30P5) (combine fine30P6 fine30P7))) (combine (combine (combine fine30P8 fine30P9) (combine fine30P10 fine30P11)) (combine (combine fine30P12 fine30P13) (combine fine30P14 fine30P15))))
#print axioms fine30

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
