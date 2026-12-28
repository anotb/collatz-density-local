module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine12P0 : ∀ i < 512, Fine profile (98304+i) := by decide +kernel
private theorem fine12P1 : ∀ i < 512, Fine profile (98816+i) := by decide +kernel
private theorem fine12P2 : ∀ i < 512, Fine profile (99328+i) := by decide +kernel
private theorem fine12P3 : ∀ i < 512, Fine profile (99840+i) := by decide +kernel
private theorem fine12P4 : ∀ i < 512, Fine profile (100352+i) := by decide +kernel
private theorem fine12P5 : ∀ i < 512, Fine profile (100864+i) := by decide +kernel
private theorem fine12P6 : ∀ i < 512, Fine profile (101376+i) := by decide +kernel
private theorem fine12P7 : ∀ i < 512, Fine profile (101888+i) := by decide +kernel
private theorem fine12P8 : ∀ i < 512, Fine profile (102400+i) := by decide +kernel
private theorem fine12P9 : ∀ i < 512, Fine profile (102912+i) := by decide +kernel
private theorem fine12P10 : ∀ i < 512, Fine profile (103424+i) := by decide +kernel
private theorem fine12P11 : ∀ i < 512, Fine profile (103936+i) := by decide +kernel
private theorem fine12P12 : ∀ i < 512, Fine profile (104448+i) := by decide +kernel
private theorem fine12P13 : ∀ i < 512, Fine profile (104960+i) := by decide +kernel
private theorem fine12P14 : ∀ i < 512, Fine profile (105472+i) := by decide +kernel
private theorem fine12P15 : ∀ i < 512, Fine profile (105984+i) := by decide +kernel
theorem fine12 : ∀ i < 8192, Fine profile (98304+i) :=
  (combine (combine (combine (combine fine12P0 fine12P1) (combine fine12P2 fine12P3)) (combine (combine fine12P4 fine12P5) (combine fine12P6 fine12P7))) (combine (combine (combine fine12P8 fine12P9) (combine fine12P10 fine12P11)) (combine (combine fine12P12 fine12P13) (combine fine12P14 fine12P15))))
#print axioms fine12

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
