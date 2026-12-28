module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine43P0 : ∀ i < 512, Fine profile (352256+i) := by decide +kernel
private theorem fine43P1 : ∀ i < 512, Fine profile (352768+i) := by decide +kernel
private theorem fine43P2 : ∀ i < 512, Fine profile (353280+i) := by decide +kernel
private theorem fine43P3 : ∀ i < 512, Fine profile (353792+i) := by decide +kernel
private theorem fine43P4 : ∀ i < 512, Fine profile (354304+i) := by decide +kernel
private theorem fine43P5 : ∀ i < 512, Fine profile (354816+i) := by decide +kernel
private theorem fine43P6 : ∀ i < 512, Fine profile (355328+i) := by decide +kernel
private theorem fine43P7 : ∀ i < 512, Fine profile (355840+i) := by decide +kernel
private theorem fine43P8 : ∀ i < 512, Fine profile (356352+i) := by decide +kernel
private theorem fine43P9 : ∀ i < 512, Fine profile (356864+i) := by decide +kernel
private theorem fine43P10 : ∀ i < 512, Fine profile (357376+i) := by decide +kernel
private theorem fine43P11 : ∀ i < 512, Fine profile (357888+i) := by decide +kernel
private theorem fine43P12 : ∀ i < 512, Fine profile (358400+i) := by decide +kernel
private theorem fine43P13 : ∀ i < 512, Fine profile (358912+i) := by decide +kernel
private theorem fine43P14 : ∀ i < 512, Fine profile (359424+i) := by decide +kernel
private theorem fine43P15 : ∀ i < 512, Fine profile (359936+i) := by decide +kernel
theorem fine43 : ∀ i < 8192, Fine profile (352256+i) :=
  (combine (combine (combine (combine fine43P0 fine43P1) (combine fine43P2 fine43P3)) (combine (combine fine43P4 fine43P5) (combine fine43P6 fine43P7))) (combine (combine (combine fine43P8 fine43P9) (combine fine43P10 fine43P11)) (combine (combine fine43P12 fine43P13) (combine fine43P14 fine43P15))))
#print axioms fine43

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
