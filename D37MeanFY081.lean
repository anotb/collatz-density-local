module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine81P0 : ∀ i < 512, Fine profile (663552+i) := by decide +kernel
private theorem fine81P1 : ∀ i < 512, Fine profile (664064+i) := by decide +kernel
private theorem fine81P2 : ∀ i < 512, Fine profile (664576+i) := by decide +kernel
private theorem fine81P3 : ∀ i < 512, Fine profile (665088+i) := by decide +kernel
private theorem fine81P4 : ∀ i < 512, Fine profile (665600+i) := by decide +kernel
private theorem fine81P5 : ∀ i < 512, Fine profile (666112+i) := by decide +kernel
private theorem fine81P6 : ∀ i < 512, Fine profile (666624+i) := by decide +kernel
private theorem fine81P7 : ∀ i < 512, Fine profile (667136+i) := by decide +kernel
private theorem fine81P8 : ∀ i < 512, Fine profile (667648+i) := by decide +kernel
private theorem fine81P9 : ∀ i < 512, Fine profile (668160+i) := by decide +kernel
private theorem fine81P10 : ∀ i < 512, Fine profile (668672+i) := by decide +kernel
private theorem fine81P11 : ∀ i < 512, Fine profile (669184+i) := by decide +kernel
private theorem fine81P12 : ∀ i < 512, Fine profile (669696+i) := by decide +kernel
private theorem fine81P13 : ∀ i < 512, Fine profile (670208+i) := by decide +kernel
private theorem fine81P14 : ∀ i < 512, Fine profile (670720+i) := by decide +kernel
private theorem fine81P15 : ∀ i < 512, Fine profile (671232+i) := by decide +kernel
theorem fine81 : ∀ i < 8192, Fine profile (663552+i) :=
  (combine (combine (combine (combine fine81P0 fine81P1) (combine fine81P2 fine81P3)) (combine (combine fine81P4 fine81P5) (combine fine81P6 fine81P7))) (combine (combine (combine fine81P8 fine81P9) (combine fine81P10 fine81P11)) (combine (combine fine81P12 fine81P13) (combine fine81P14 fine81P15))))
#print axioms fine81

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
