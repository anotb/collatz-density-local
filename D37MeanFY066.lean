module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine66P0 : ∀ i < 512, Fine profile (540672+i) := by decide +kernel
private theorem fine66P1 : ∀ i < 512, Fine profile (541184+i) := by decide +kernel
private theorem fine66P2 : ∀ i < 512, Fine profile (541696+i) := by decide +kernel
private theorem fine66P3 : ∀ i < 512, Fine profile (542208+i) := by decide +kernel
private theorem fine66P4 : ∀ i < 512, Fine profile (542720+i) := by decide +kernel
private theorem fine66P5 : ∀ i < 512, Fine profile (543232+i) := by decide +kernel
private theorem fine66P6 : ∀ i < 512, Fine profile (543744+i) := by decide +kernel
private theorem fine66P7 : ∀ i < 512, Fine profile (544256+i) := by decide +kernel
private theorem fine66P8 : ∀ i < 512, Fine profile (544768+i) := by decide +kernel
private theorem fine66P9 : ∀ i < 512, Fine profile (545280+i) := by decide +kernel
private theorem fine66P10 : ∀ i < 512, Fine profile (545792+i) := by decide +kernel
private theorem fine66P11 : ∀ i < 512, Fine profile (546304+i) := by decide +kernel
private theorem fine66P12 : ∀ i < 512, Fine profile (546816+i) := by decide +kernel
private theorem fine66P13 : ∀ i < 512, Fine profile (547328+i) := by decide +kernel
private theorem fine66P14 : ∀ i < 512, Fine profile (547840+i) := by decide +kernel
private theorem fine66P15 : ∀ i < 512, Fine profile (548352+i) := by decide +kernel
theorem fine66 : ∀ i < 8192, Fine profile (540672+i) :=
  (combine (combine (combine (combine fine66P0 fine66P1) (combine fine66P2 fine66P3)) (combine (combine fine66P4 fine66P5) (combine fine66P6 fine66P7))) (combine (combine (combine fine66P8 fine66P9) (combine fine66P10 fine66P11)) (combine (combine fine66P12 fine66P13) (combine fine66P14 fine66P15))))
#print axioms fine66

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
