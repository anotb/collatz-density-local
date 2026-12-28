module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine73P0 : ∀ i < 512, Fine profile (598016+i) := by decide +kernel
private theorem fine73P1 : ∀ i < 512, Fine profile (598528+i) := by decide +kernel
private theorem fine73P2 : ∀ i < 512, Fine profile (599040+i) := by decide +kernel
private theorem fine73P3 : ∀ i < 512, Fine profile (599552+i) := by decide +kernel
private theorem fine73P4 : ∀ i < 512, Fine profile (600064+i) := by decide +kernel
private theorem fine73P5 : ∀ i < 512, Fine profile (600576+i) := by decide +kernel
private theorem fine73P6 : ∀ i < 512, Fine profile (601088+i) := by decide +kernel
private theorem fine73P7 : ∀ i < 512, Fine profile (601600+i) := by decide +kernel
private theorem fine73P8 : ∀ i < 512, Fine profile (602112+i) := by decide +kernel
private theorem fine73P9 : ∀ i < 512, Fine profile (602624+i) := by decide +kernel
private theorem fine73P10 : ∀ i < 512, Fine profile (603136+i) := by decide +kernel
private theorem fine73P11 : ∀ i < 512, Fine profile (603648+i) := by decide +kernel
private theorem fine73P12 : ∀ i < 512, Fine profile (604160+i) := by decide +kernel
private theorem fine73P13 : ∀ i < 512, Fine profile (604672+i) := by decide +kernel
private theorem fine73P14 : ∀ i < 512, Fine profile (605184+i) := by decide +kernel
private theorem fine73P15 : ∀ i < 512, Fine profile (605696+i) := by decide +kernel
theorem fine73 : ∀ i < 8192, Fine profile (598016+i) :=
  (combine (combine (combine (combine fine73P0 fine73P1) (combine fine73P2 fine73P3)) (combine (combine fine73P4 fine73P5) (combine fine73P6 fine73P7))) (combine (combine (combine fine73P8 fine73P9) (combine fine73P10 fine73P11)) (combine (combine fine73P12 fine73P13) (combine fine73P14 fine73P15))))
#print axioms fine73

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
