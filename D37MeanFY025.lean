module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine25P0 : ∀ i < 512, Fine profile (204800+i) := by decide +kernel
private theorem fine25P1 : ∀ i < 512, Fine profile (205312+i) := by decide +kernel
private theorem fine25P2 : ∀ i < 512, Fine profile (205824+i) := by decide +kernel
private theorem fine25P3 : ∀ i < 512, Fine profile (206336+i) := by decide +kernel
private theorem fine25P4 : ∀ i < 512, Fine profile (206848+i) := by decide +kernel
private theorem fine25P5 : ∀ i < 512, Fine profile (207360+i) := by decide +kernel
private theorem fine25P6 : ∀ i < 512, Fine profile (207872+i) := by decide +kernel
private theorem fine25P7 : ∀ i < 512, Fine profile (208384+i) := by decide +kernel
private theorem fine25P8 : ∀ i < 512, Fine profile (208896+i) := by decide +kernel
private theorem fine25P9 : ∀ i < 512, Fine profile (209408+i) := by decide +kernel
private theorem fine25P10 : ∀ i < 512, Fine profile (209920+i) := by decide +kernel
private theorem fine25P11 : ∀ i < 512, Fine profile (210432+i) := by decide +kernel
private theorem fine25P12 : ∀ i < 512, Fine profile (210944+i) := by decide +kernel
private theorem fine25P13 : ∀ i < 512, Fine profile (211456+i) := by decide +kernel
private theorem fine25P14 : ∀ i < 512, Fine profile (211968+i) := by decide +kernel
private theorem fine25P15 : ∀ i < 512, Fine profile (212480+i) := by decide +kernel
theorem fine25 : ∀ i < 8192, Fine profile (204800+i) :=
  (combine (combine (combine (combine fine25P0 fine25P1) (combine fine25P2 fine25P3)) (combine (combine fine25P4 fine25P5) (combine fine25P6 fine25P7))) (combine (combine (combine fine25P8 fine25P9) (combine fine25P10 fine25P11)) (combine (combine fine25P12 fine25P13) (combine fine25P14 fine25P15))))
#print axioms fine25

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
