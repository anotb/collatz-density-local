module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine34P0 : ∀ i < 512, Fine profile (278528+i) := by decide +kernel
private theorem fine34P1 : ∀ i < 512, Fine profile (279040+i) := by decide +kernel
private theorem fine34P2 : ∀ i < 512, Fine profile (279552+i) := by decide +kernel
private theorem fine34P3 : ∀ i < 512, Fine profile (280064+i) := by decide +kernel
private theorem fine34P4 : ∀ i < 512, Fine profile (280576+i) := by decide +kernel
private theorem fine34P5 : ∀ i < 512, Fine profile (281088+i) := by decide +kernel
private theorem fine34P6 : ∀ i < 512, Fine profile (281600+i) := by decide +kernel
private theorem fine34P7 : ∀ i < 512, Fine profile (282112+i) := by decide +kernel
private theorem fine34P8 : ∀ i < 512, Fine profile (282624+i) := by decide +kernel
private theorem fine34P9 : ∀ i < 512, Fine profile (283136+i) := by decide +kernel
private theorem fine34P10 : ∀ i < 512, Fine profile (283648+i) := by decide +kernel
private theorem fine34P11 : ∀ i < 512, Fine profile (284160+i) := by decide +kernel
private theorem fine34P12 : ∀ i < 512, Fine profile (284672+i) := by decide +kernel
private theorem fine34P13 : ∀ i < 512, Fine profile (285184+i) := by decide +kernel
private theorem fine34P14 : ∀ i < 512, Fine profile (285696+i) := by decide +kernel
private theorem fine34P15 : ∀ i < 512, Fine profile (286208+i) := by decide +kernel
theorem fine34 : ∀ i < 8192, Fine profile (278528+i) :=
  (combine (combine (combine (combine fine34P0 fine34P1) (combine fine34P2 fine34P3)) (combine (combine fine34P4 fine34P5) (combine fine34P6 fine34P7))) (combine (combine (combine fine34P8 fine34P9) (combine fine34P10 fine34P11)) (combine (combine fine34P12 fine34P13) (combine fine34P14 fine34P15))))
#print axioms fine34

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
