module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine86P0 : ∀ i < 512, Fine profile (704512+i) := by decide +kernel
private theorem fine86P1 : ∀ i < 512, Fine profile (705024+i) := by decide +kernel
private theorem fine86P2 : ∀ i < 512, Fine profile (705536+i) := by decide +kernel
private theorem fine86P3 : ∀ i < 512, Fine profile (706048+i) := by decide +kernel
private theorem fine86P4 : ∀ i < 512, Fine profile (706560+i) := by decide +kernel
private theorem fine86P5 : ∀ i < 512, Fine profile (707072+i) := by decide +kernel
private theorem fine86P6 : ∀ i < 512, Fine profile (707584+i) := by decide +kernel
private theorem fine86P7 : ∀ i < 512, Fine profile (708096+i) := by decide +kernel
private theorem fine86P8 : ∀ i < 512, Fine profile (708608+i) := by decide +kernel
private theorem fine86P9 : ∀ i < 512, Fine profile (709120+i) := by decide +kernel
private theorem fine86P10 : ∀ i < 512, Fine profile (709632+i) := by decide +kernel
private theorem fine86P11 : ∀ i < 512, Fine profile (710144+i) := by decide +kernel
private theorem fine86P12 : ∀ i < 512, Fine profile (710656+i) := by decide +kernel
private theorem fine86P13 : ∀ i < 512, Fine profile (711168+i) := by decide +kernel
private theorem fine86P14 : ∀ i < 512, Fine profile (711680+i) := by decide +kernel
private theorem fine86P15 : ∀ i < 512, Fine profile (712192+i) := by decide +kernel
theorem fine86 : ∀ i < 8192, Fine profile (704512+i) :=
  (combine (combine (combine (combine fine86P0 fine86P1) (combine fine86P2 fine86P3)) (combine (combine fine86P4 fine86P5) (combine fine86P6 fine86P7))) (combine (combine (combine fine86P8 fine86P9) (combine fine86P10 fine86P11)) (combine (combine fine86P12 fine86P13) (combine fine86P14 fine86P15))))
#print axioms fine86

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
