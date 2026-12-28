module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine14P0 : ∀ i < 512, Fine profile (114688+i) := by decide +kernel
private theorem fine14P1 : ∀ i < 512, Fine profile (115200+i) := by decide +kernel
private theorem fine14P2 : ∀ i < 512, Fine profile (115712+i) := by decide +kernel
private theorem fine14P3 : ∀ i < 512, Fine profile (116224+i) := by decide +kernel
private theorem fine14P4 : ∀ i < 512, Fine profile (116736+i) := by decide +kernel
private theorem fine14P5 : ∀ i < 512, Fine profile (117248+i) := by decide +kernel
private theorem fine14P6 : ∀ i < 512, Fine profile (117760+i) := by decide +kernel
private theorem fine14P7 : ∀ i < 512, Fine profile (118272+i) := by decide +kernel
private theorem fine14P8 : ∀ i < 512, Fine profile (118784+i) := by decide +kernel
private theorem fine14P9 : ∀ i < 512, Fine profile (119296+i) := by decide +kernel
private theorem fine14P10 : ∀ i < 512, Fine profile (119808+i) := by decide +kernel
private theorem fine14P11 : ∀ i < 512, Fine profile (120320+i) := by decide +kernel
private theorem fine14P12 : ∀ i < 512, Fine profile (120832+i) := by decide +kernel
private theorem fine14P13 : ∀ i < 512, Fine profile (121344+i) := by decide +kernel
private theorem fine14P14 : ∀ i < 512, Fine profile (121856+i) := by decide +kernel
private theorem fine14P15 : ∀ i < 512, Fine profile (122368+i) := by decide +kernel
theorem fine14 : ∀ i < 8192, Fine profile (114688+i) :=
  (combine (combine (combine (combine fine14P0 fine14P1) (combine fine14P2 fine14P3)) (combine (combine fine14P4 fine14P5) (combine fine14P6 fine14P7))) (combine (combine (combine fine14P8 fine14P9) (combine fine14P10 fine14P11)) (combine (combine fine14P12 fine14P13) (combine fine14P14 fine14P15))))
#print axioms fine14

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
