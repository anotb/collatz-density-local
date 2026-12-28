module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine62P0 : ∀ i < 512, Fine profile (507904+i) := by decide +kernel
private theorem fine62P1 : ∀ i < 512, Fine profile (508416+i) := by decide +kernel
private theorem fine62P2 : ∀ i < 512, Fine profile (508928+i) := by decide +kernel
private theorem fine62P3 : ∀ i < 512, Fine profile (509440+i) := by decide +kernel
private theorem fine62P4 : ∀ i < 512, Fine profile (509952+i) := by decide +kernel
private theorem fine62P5 : ∀ i < 512, Fine profile (510464+i) := by decide +kernel
private theorem fine62P6 : ∀ i < 512, Fine profile (510976+i) := by decide +kernel
private theorem fine62P7 : ∀ i < 512, Fine profile (511488+i) := by decide +kernel
private theorem fine62P8 : ∀ i < 512, Fine profile (512000+i) := by decide +kernel
private theorem fine62P9 : ∀ i < 512, Fine profile (512512+i) := by decide +kernel
private theorem fine62P10 : ∀ i < 512, Fine profile (513024+i) := by decide +kernel
private theorem fine62P11 : ∀ i < 512, Fine profile (513536+i) := by decide +kernel
private theorem fine62P12 : ∀ i < 512, Fine profile (514048+i) := by decide +kernel
private theorem fine62P13 : ∀ i < 512, Fine profile (514560+i) := by decide +kernel
private theorem fine62P14 : ∀ i < 512, Fine profile (515072+i) := by decide +kernel
private theorem fine62P15 : ∀ i < 512, Fine profile (515584+i) := by decide +kernel
theorem fine62 : ∀ i < 8192, Fine profile (507904+i) :=
  (combine (combine (combine (combine fine62P0 fine62P1) (combine fine62P2 fine62P3)) (combine (combine fine62P4 fine62P5) (combine fine62P6 fine62P7))) (combine (combine (combine fine62P8 fine62P9) (combine fine62P10 fine62P11)) (combine (combine fine62P12 fine62P13) (combine fine62P14 fine62P15))))
#print axioms fine62

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
