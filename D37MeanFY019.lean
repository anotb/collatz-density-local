module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine19P0 : ∀ i < 512, Fine profile (155648+i) := by decide +kernel
private theorem fine19P1 : ∀ i < 512, Fine profile (156160+i) := by decide +kernel
private theorem fine19P2 : ∀ i < 512, Fine profile (156672+i) := by decide +kernel
private theorem fine19P3 : ∀ i < 512, Fine profile (157184+i) := by decide +kernel
private theorem fine19P4 : ∀ i < 512, Fine profile (157696+i) := by decide +kernel
private theorem fine19P5 : ∀ i < 512, Fine profile (158208+i) := by decide +kernel
private theorem fine19P6 : ∀ i < 512, Fine profile (158720+i) := by decide +kernel
private theorem fine19P7 : ∀ i < 512, Fine profile (159232+i) := by decide +kernel
private theorem fine19P8 : ∀ i < 512, Fine profile (159744+i) := by decide +kernel
private theorem fine19P9 : ∀ i < 512, Fine profile (160256+i) := by decide +kernel
private theorem fine19P10 : ∀ i < 512, Fine profile (160768+i) := by decide +kernel
private theorem fine19P11 : ∀ i < 512, Fine profile (161280+i) := by decide +kernel
private theorem fine19P12 : ∀ i < 512, Fine profile (161792+i) := by decide +kernel
private theorem fine19P13 : ∀ i < 512, Fine profile (162304+i) := by decide +kernel
private theorem fine19P14 : ∀ i < 512, Fine profile (162816+i) := by decide +kernel
private theorem fine19P15 : ∀ i < 512, Fine profile (163328+i) := by decide +kernel
theorem fine19 : ∀ i < 8192, Fine profile (155648+i) :=
  (combine (combine (combine (combine fine19P0 fine19P1) (combine fine19P2 fine19P3)) (combine (combine fine19P4 fine19P5) (combine fine19P6 fine19P7))) (combine (combine (combine fine19P8 fine19P9) (combine fine19P10 fine19P11)) (combine (combine fine19P12 fine19P13) (combine fine19P14 fine19P15))))
#print axioms fine19

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
