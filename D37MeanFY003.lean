module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine3P0 : ∀ i < 512, Fine profile (24576+i) := by decide +kernel
private theorem fine3P1 : ∀ i < 512, Fine profile (25088+i) := by decide +kernel
private theorem fine3P2 : ∀ i < 512, Fine profile (25600+i) := by decide +kernel
private theorem fine3P3 : ∀ i < 512, Fine profile (26112+i) := by decide +kernel
private theorem fine3P4 : ∀ i < 512, Fine profile (26624+i) := by decide +kernel
private theorem fine3P5 : ∀ i < 512, Fine profile (27136+i) := by decide +kernel
private theorem fine3P6 : ∀ i < 512, Fine profile (27648+i) := by decide +kernel
private theorem fine3P7 : ∀ i < 512, Fine profile (28160+i) := by decide +kernel
private theorem fine3P8 : ∀ i < 512, Fine profile (28672+i) := by decide +kernel
private theorem fine3P9 : ∀ i < 512, Fine profile (29184+i) := by decide +kernel
private theorem fine3P10 : ∀ i < 512, Fine profile (29696+i) := by decide +kernel
private theorem fine3P11 : ∀ i < 512, Fine profile (30208+i) := by decide +kernel
private theorem fine3P12 : ∀ i < 512, Fine profile (30720+i) := by decide +kernel
private theorem fine3P13 : ∀ i < 512, Fine profile (31232+i) := by decide +kernel
private theorem fine3P14 : ∀ i < 512, Fine profile (31744+i) := by decide +kernel
private theorem fine3P15 : ∀ i < 512, Fine profile (32256+i) := by decide +kernel
theorem fine3 : ∀ i < 8192, Fine profile (24576+i) :=
  (combine (combine (combine (combine fine3P0 fine3P1) (combine fine3P2 fine3P3)) (combine (combine fine3P4 fine3P5) (combine fine3P6 fine3P7))) (combine (combine (combine fine3P8 fine3P9) (combine fine3P10 fine3P11)) (combine (combine fine3P12 fine3P13) (combine fine3P14 fine3P15))))
#print axioms fine3

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
