module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine58P0 : ∀ i < 512, Fine profile (475136+i) := by decide +kernel
private theorem fine58P1 : ∀ i < 512, Fine profile (475648+i) := by decide +kernel
private theorem fine58P2 : ∀ i < 512, Fine profile (476160+i) := by decide +kernel
private theorem fine58P3 : ∀ i < 512, Fine profile (476672+i) := by decide +kernel
private theorem fine58P4 : ∀ i < 512, Fine profile (477184+i) := by decide +kernel
private theorem fine58P5 : ∀ i < 512, Fine profile (477696+i) := by decide +kernel
private theorem fine58P6 : ∀ i < 512, Fine profile (478208+i) := by decide +kernel
private theorem fine58P7 : ∀ i < 512, Fine profile (478720+i) := by decide +kernel
private theorem fine58P8 : ∀ i < 512, Fine profile (479232+i) := by decide +kernel
private theorem fine58P9 : ∀ i < 512, Fine profile (479744+i) := by decide +kernel
private theorem fine58P10 : ∀ i < 512, Fine profile (480256+i) := by decide +kernel
private theorem fine58P11 : ∀ i < 512, Fine profile (480768+i) := by decide +kernel
private theorem fine58P12 : ∀ i < 512, Fine profile (481280+i) := by decide +kernel
private theorem fine58P13 : ∀ i < 512, Fine profile (481792+i) := by decide +kernel
private theorem fine58P14 : ∀ i < 512, Fine profile (482304+i) := by decide +kernel
private theorem fine58P15 : ∀ i < 512, Fine profile (482816+i) := by decide +kernel
theorem fine58 : ∀ i < 8192, Fine profile (475136+i) :=
  (combine (combine (combine (combine fine58P0 fine58P1) (combine fine58P2 fine58P3)) (combine (combine fine58P4 fine58P5) (combine fine58P6 fine58P7))) (combine (combine (combine fine58P8 fine58P9) (combine fine58P10 fine58P11)) (combine (combine fine58P12 fine58P13) (combine fine58P14 fine58P15))))
#print axioms fine58

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
