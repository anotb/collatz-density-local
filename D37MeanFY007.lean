module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine7P0 : ∀ i < 512, Fine profile (57344+i) := by decide +kernel
private theorem fine7P1 : ∀ i < 512, Fine profile (57856+i) := by decide +kernel
private theorem fine7P2 : ∀ i < 512, Fine profile (58368+i) := by decide +kernel
private theorem fine7P3 : ∀ i < 512, Fine profile (58880+i) := by decide +kernel
private theorem fine7P4 : ∀ i < 512, Fine profile (59392+i) := by decide +kernel
private theorem fine7P5 : ∀ i < 512, Fine profile (59904+i) := by decide +kernel
private theorem fine7P6 : ∀ i < 512, Fine profile (60416+i) := by decide +kernel
private theorem fine7P7 : ∀ i < 512, Fine profile (60928+i) := by decide +kernel
private theorem fine7P8 : ∀ i < 512, Fine profile (61440+i) := by decide +kernel
private theorem fine7P9 : ∀ i < 512, Fine profile (61952+i) := by decide +kernel
private theorem fine7P10 : ∀ i < 512, Fine profile (62464+i) := by decide +kernel
private theorem fine7P11 : ∀ i < 512, Fine profile (62976+i) := by decide +kernel
private theorem fine7P12 : ∀ i < 512, Fine profile (63488+i) := by decide +kernel
private theorem fine7P13 : ∀ i < 512, Fine profile (64000+i) := by decide +kernel
private theorem fine7P14 : ∀ i < 512, Fine profile (64512+i) := by decide +kernel
private theorem fine7P15 : ∀ i < 512, Fine profile (65024+i) := by decide +kernel
theorem fine7 : ∀ i < 8192, Fine profile (57344+i) :=
  (combine (combine (combine (combine fine7P0 fine7P1) (combine fine7P2 fine7P3)) (combine (combine fine7P4 fine7P5) (combine fine7P6 fine7P7))) (combine (combine (combine fine7P8 fine7P9) (combine fine7P10 fine7P11)) (combine (combine fine7P12 fine7P13) (combine fine7P14 fine7P15))))
#print axioms fine7

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
