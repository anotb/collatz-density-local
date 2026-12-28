module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine28P0 : ∀ i < 512, Fine profile (229376+i) := by decide +kernel
private theorem fine28P1 : ∀ i < 512, Fine profile (229888+i) := by decide +kernel
private theorem fine28P2 : ∀ i < 512, Fine profile (230400+i) := by decide +kernel
private theorem fine28P3 : ∀ i < 512, Fine profile (230912+i) := by decide +kernel
private theorem fine28P4 : ∀ i < 512, Fine profile (231424+i) := by decide +kernel
private theorem fine28P5 : ∀ i < 512, Fine profile (231936+i) := by decide +kernel
private theorem fine28P6 : ∀ i < 512, Fine profile (232448+i) := by decide +kernel
private theorem fine28P7 : ∀ i < 512, Fine profile (232960+i) := by decide +kernel
private theorem fine28P8 : ∀ i < 512, Fine profile (233472+i) := by decide +kernel
private theorem fine28P9 : ∀ i < 512, Fine profile (233984+i) := by decide +kernel
private theorem fine28P10 : ∀ i < 512, Fine profile (234496+i) := by decide +kernel
private theorem fine28P11 : ∀ i < 512, Fine profile (235008+i) := by decide +kernel
private theorem fine28P12 : ∀ i < 512, Fine profile (235520+i) := by decide +kernel
private theorem fine28P13 : ∀ i < 512, Fine profile (236032+i) := by decide +kernel
private theorem fine28P14 : ∀ i < 512, Fine profile (236544+i) := by decide +kernel
private theorem fine28P15 : ∀ i < 512, Fine profile (237056+i) := by decide +kernel
theorem fine28 : ∀ i < 8192, Fine profile (229376+i) :=
  (combine (combine (combine (combine fine28P0 fine28P1) (combine fine28P2 fine28P3)) (combine (combine fine28P4 fine28P5) (combine fine28P6 fine28P7))) (combine (combine (combine fine28P8 fine28P9) (combine fine28P10 fine28P11)) (combine (combine fine28P12 fine28P13) (combine fine28P14 fine28P15))))
#print axioms fine28

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
