module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine85P0 : ∀ i < 512, Fine profile (696320+i) := by decide +kernel
private theorem fine85P1 : ∀ i < 512, Fine profile (696832+i) := by decide +kernel
private theorem fine85P2 : ∀ i < 512, Fine profile (697344+i) := by decide +kernel
private theorem fine85P3 : ∀ i < 512, Fine profile (697856+i) := by decide +kernel
private theorem fine85P4 : ∀ i < 512, Fine profile (698368+i) := by decide +kernel
private theorem fine85P5 : ∀ i < 512, Fine profile (698880+i) := by decide +kernel
private theorem fine85P6 : ∀ i < 512, Fine profile (699392+i) := by decide +kernel
private theorem fine85P7 : ∀ i < 512, Fine profile (699904+i) := by decide +kernel
private theorem fine85P8 : ∀ i < 512, Fine profile (700416+i) := by decide +kernel
private theorem fine85P9 : ∀ i < 512, Fine profile (700928+i) := by decide +kernel
private theorem fine85P10 : ∀ i < 512, Fine profile (701440+i) := by decide +kernel
private theorem fine85P11 : ∀ i < 512, Fine profile (701952+i) := by decide +kernel
private theorem fine85P12 : ∀ i < 512, Fine profile (702464+i) := by decide +kernel
private theorem fine85P13 : ∀ i < 512, Fine profile (702976+i) := by decide +kernel
private theorem fine85P14 : ∀ i < 512, Fine profile (703488+i) := by decide +kernel
private theorem fine85P15 : ∀ i < 512, Fine profile (704000+i) := by decide +kernel
theorem fine85 : ∀ i < 8192, Fine profile (696320+i) :=
  (combine (combine (combine (combine fine85P0 fine85P1) (combine fine85P2 fine85P3)) (combine (combine fine85P4 fine85P5) (combine fine85P6 fine85P7))) (combine (combine (combine fine85P8 fine85P9) (combine fine85P10 fine85P11)) (combine (combine fine85P12 fine85P13) (combine fine85P14 fine85P15))))
#print axioms fine85

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
