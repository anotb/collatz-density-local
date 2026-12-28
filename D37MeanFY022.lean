module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine22P0 : ∀ i < 512, Fine profile (180224+i) := by decide +kernel
private theorem fine22P1 : ∀ i < 512, Fine profile (180736+i) := by decide +kernel
private theorem fine22P2 : ∀ i < 512, Fine profile (181248+i) := by decide +kernel
private theorem fine22P3 : ∀ i < 512, Fine profile (181760+i) := by decide +kernel
private theorem fine22P4 : ∀ i < 512, Fine profile (182272+i) := by decide +kernel
private theorem fine22P5 : ∀ i < 512, Fine profile (182784+i) := by decide +kernel
private theorem fine22P6 : ∀ i < 512, Fine profile (183296+i) := by decide +kernel
private theorem fine22P7 : ∀ i < 512, Fine profile (183808+i) := by decide +kernel
private theorem fine22P8 : ∀ i < 512, Fine profile (184320+i) := by decide +kernel
private theorem fine22P9 : ∀ i < 512, Fine profile (184832+i) := by decide +kernel
private theorem fine22P10 : ∀ i < 512, Fine profile (185344+i) := by decide +kernel
private theorem fine22P11 : ∀ i < 512, Fine profile (185856+i) := by decide +kernel
private theorem fine22P12 : ∀ i < 512, Fine profile (186368+i) := by decide +kernel
private theorem fine22P13 : ∀ i < 512, Fine profile (186880+i) := by decide +kernel
private theorem fine22P14 : ∀ i < 512, Fine profile (187392+i) := by decide +kernel
private theorem fine22P15 : ∀ i < 512, Fine profile (187904+i) := by decide +kernel
theorem fine22 : ∀ i < 8192, Fine profile (180224+i) :=
  (combine (combine (combine (combine fine22P0 fine22P1) (combine fine22P2 fine22P3)) (combine (combine fine22P4 fine22P5) (combine fine22P6 fine22P7))) (combine (combine (combine fine22P8 fine22P9) (combine fine22P10 fine22P11)) (combine (combine fine22P12 fine22P13) (combine fine22P14 fine22P15))))
#print axioms fine22

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
