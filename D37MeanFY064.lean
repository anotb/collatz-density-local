module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine64P0 : ∀ i < 512, Fine profile (524288+i) := by decide +kernel
private theorem fine64P1 : ∀ i < 512, Fine profile (524800+i) := by decide +kernel
private theorem fine64P2 : ∀ i < 512, Fine profile (525312+i) := by decide +kernel
private theorem fine64P3 : ∀ i < 512, Fine profile (525824+i) := by decide +kernel
private theorem fine64P4 : ∀ i < 512, Fine profile (526336+i) := by decide +kernel
private theorem fine64P5 : ∀ i < 512, Fine profile (526848+i) := by decide +kernel
private theorem fine64P6 : ∀ i < 512, Fine profile (527360+i) := by decide +kernel
private theorem fine64P7 : ∀ i < 512, Fine profile (527872+i) := by decide +kernel
private theorem fine64P8 : ∀ i < 512, Fine profile (528384+i) := by decide +kernel
private theorem fine64P9 : ∀ i < 512, Fine profile (528896+i) := by decide +kernel
private theorem fine64P10 : ∀ i < 512, Fine profile (529408+i) := by decide +kernel
private theorem fine64P11 : ∀ i < 512, Fine profile (529920+i) := by decide +kernel
private theorem fine64P12 : ∀ i < 512, Fine profile (530432+i) := by decide +kernel
private theorem fine64P13 : ∀ i < 512, Fine profile (530944+i) := by decide +kernel
private theorem fine64P14 : ∀ i < 512, Fine profile (531456+i) := by decide +kernel
private theorem fine64P15 : ∀ i < 512, Fine profile (531968+i) := by decide +kernel
theorem fine64 : ∀ i < 8192, Fine profile (524288+i) :=
  (combine (combine (combine (combine fine64P0 fine64P1) (combine fine64P2 fine64P3)) (combine (combine fine64P4 fine64P5) (combine fine64P6 fine64P7))) (combine (combine (combine fine64P8 fine64P9) (combine fine64P10 fine64P11)) (combine (combine fine64P12 fine64P13) (combine fine64P14 fine64P15))))
#print axioms fine64

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
