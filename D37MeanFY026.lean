module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine26P0 : ∀ i < 512, Fine profile (212992+i) := by decide +kernel
private theorem fine26P1 : ∀ i < 512, Fine profile (213504+i) := by decide +kernel
private theorem fine26P2 : ∀ i < 512, Fine profile (214016+i) := by decide +kernel
private theorem fine26P3 : ∀ i < 512, Fine profile (214528+i) := by decide +kernel
private theorem fine26P4 : ∀ i < 512, Fine profile (215040+i) := by decide +kernel
private theorem fine26P5 : ∀ i < 512, Fine profile (215552+i) := by decide +kernel
private theorem fine26P6 : ∀ i < 512, Fine profile (216064+i) := by decide +kernel
private theorem fine26P7 : ∀ i < 512, Fine profile (216576+i) := by decide +kernel
private theorem fine26P8 : ∀ i < 512, Fine profile (217088+i) := by decide +kernel
private theorem fine26P9 : ∀ i < 512, Fine profile (217600+i) := by decide +kernel
private theorem fine26P10 : ∀ i < 512, Fine profile (218112+i) := by decide +kernel
private theorem fine26P11 : ∀ i < 512, Fine profile (218624+i) := by decide +kernel
private theorem fine26P12 : ∀ i < 512, Fine profile (219136+i) := by decide +kernel
private theorem fine26P13 : ∀ i < 512, Fine profile (219648+i) := by decide +kernel
private theorem fine26P14 : ∀ i < 512, Fine profile (220160+i) := by decide +kernel
private theorem fine26P15 : ∀ i < 512, Fine profile (220672+i) := by decide +kernel
theorem fine26 : ∀ i < 8192, Fine profile (212992+i) :=
  (combine (combine (combine (combine fine26P0 fine26P1) (combine fine26P2 fine26P3)) (combine (combine fine26P4 fine26P5) (combine fine26P6 fine26P7))) (combine (combine (combine fine26P8 fine26P9) (combine fine26P10 fine26P11)) (combine (combine fine26P12 fine26P13) (combine fine26P14 fine26P15))))
#print axioms fine26

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
