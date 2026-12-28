module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine53P0 : ∀ i < 512, Fine profile (434176+i) := by decide +kernel
private theorem fine53P1 : ∀ i < 512, Fine profile (434688+i) := by decide +kernel
private theorem fine53P2 : ∀ i < 512, Fine profile (435200+i) := by decide +kernel
private theorem fine53P3 : ∀ i < 512, Fine profile (435712+i) := by decide +kernel
private theorem fine53P4 : ∀ i < 512, Fine profile (436224+i) := by decide +kernel
private theorem fine53P5 : ∀ i < 512, Fine profile (436736+i) := by decide +kernel
private theorem fine53P6 : ∀ i < 512, Fine profile (437248+i) := by decide +kernel
private theorem fine53P7 : ∀ i < 512, Fine profile (437760+i) := by decide +kernel
private theorem fine53P8 : ∀ i < 512, Fine profile (438272+i) := by decide +kernel
private theorem fine53P9 : ∀ i < 512, Fine profile (438784+i) := by decide +kernel
private theorem fine53P10 : ∀ i < 512, Fine profile (439296+i) := by decide +kernel
private theorem fine53P11 : ∀ i < 512, Fine profile (439808+i) := by decide +kernel
private theorem fine53P12 : ∀ i < 512, Fine profile (440320+i) := by decide +kernel
private theorem fine53P13 : ∀ i < 512, Fine profile (440832+i) := by decide +kernel
private theorem fine53P14 : ∀ i < 512, Fine profile (441344+i) := by decide +kernel
private theorem fine53P15 : ∀ i < 512, Fine profile (441856+i) := by decide +kernel
theorem fine53 : ∀ i < 8192, Fine profile (434176+i) :=
  (combine (combine (combine (combine fine53P0 fine53P1) (combine fine53P2 fine53P3)) (combine (combine fine53P4 fine53P5) (combine fine53P6 fine53P7))) (combine (combine (combine fine53P8 fine53P9) (combine fine53P10 fine53P11)) (combine (combine fine53P12 fine53P13) (combine fine53P14 fine53P15))))
#print axioms fine53

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
