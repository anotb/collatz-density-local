module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine78P0 : ∀ i < 512, Fine profile (638976+i) := by decide +kernel
private theorem fine78P1 : ∀ i < 512, Fine profile (639488+i) := by decide +kernel
private theorem fine78P2 : ∀ i < 512, Fine profile (640000+i) := by decide +kernel
private theorem fine78P3 : ∀ i < 512, Fine profile (640512+i) := by decide +kernel
private theorem fine78P4 : ∀ i < 512, Fine profile (641024+i) := by decide +kernel
private theorem fine78P5 : ∀ i < 512, Fine profile (641536+i) := by decide +kernel
private theorem fine78P6 : ∀ i < 512, Fine profile (642048+i) := by decide +kernel
private theorem fine78P7 : ∀ i < 512, Fine profile (642560+i) := by decide +kernel
private theorem fine78P8 : ∀ i < 512, Fine profile (643072+i) := by decide +kernel
private theorem fine78P9 : ∀ i < 512, Fine profile (643584+i) := by decide +kernel
private theorem fine78P10 : ∀ i < 512, Fine profile (644096+i) := by decide +kernel
private theorem fine78P11 : ∀ i < 512, Fine profile (644608+i) := by decide +kernel
private theorem fine78P12 : ∀ i < 512, Fine profile (645120+i) := by decide +kernel
private theorem fine78P13 : ∀ i < 512, Fine profile (645632+i) := by decide +kernel
private theorem fine78P14 : ∀ i < 512, Fine profile (646144+i) := by decide +kernel
private theorem fine78P15 : ∀ i < 512, Fine profile (646656+i) := by decide +kernel
theorem fine78 : ∀ i < 8192, Fine profile (638976+i) :=
  (combine (combine (combine (combine fine78P0 fine78P1) (combine fine78P2 fine78P3)) (combine (combine fine78P4 fine78P5) (combine fine78P6 fine78P7))) (combine (combine (combine fine78P8 fine78P9) (combine fine78P10 fine78P11)) (combine (combine fine78P12 fine78P13) (combine fine78P14 fine78P15))))
#print axioms fine78

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
