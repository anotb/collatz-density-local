module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine42P0 : ∀ i < 512, Fine profile (344064+i) := by decide +kernel
private theorem fine42P1 : ∀ i < 512, Fine profile (344576+i) := by decide +kernel
private theorem fine42P2 : ∀ i < 512, Fine profile (345088+i) := by decide +kernel
private theorem fine42P3 : ∀ i < 512, Fine profile (345600+i) := by decide +kernel
private theorem fine42P4 : ∀ i < 512, Fine profile (346112+i) := by decide +kernel
private theorem fine42P5 : ∀ i < 512, Fine profile (346624+i) := by decide +kernel
private theorem fine42P6 : ∀ i < 512, Fine profile (347136+i) := by decide +kernel
private theorem fine42P7 : ∀ i < 512, Fine profile (347648+i) := by decide +kernel
private theorem fine42P8 : ∀ i < 512, Fine profile (348160+i) := by decide +kernel
private theorem fine42P9 : ∀ i < 512, Fine profile (348672+i) := by decide +kernel
private theorem fine42P10 : ∀ i < 512, Fine profile (349184+i) := by decide +kernel
private theorem fine42P11 : ∀ i < 512, Fine profile (349696+i) := by decide +kernel
private theorem fine42P12 : ∀ i < 512, Fine profile (350208+i) := by decide +kernel
private theorem fine42P13 : ∀ i < 512, Fine profile (350720+i) := by decide +kernel
private theorem fine42P14 : ∀ i < 512, Fine profile (351232+i) := by decide +kernel
private theorem fine42P15 : ∀ i < 512, Fine profile (351744+i) := by decide +kernel
theorem fine42 : ∀ i < 8192, Fine profile (344064+i) :=
  (combine (combine (combine (combine fine42P0 fine42P1) (combine fine42P2 fine42P3)) (combine (combine fine42P4 fine42P5) (combine fine42P6 fine42P7))) (combine (combine (combine fine42P8 fine42P9) (combine fine42P10 fine42P11)) (combine (combine fine42P12 fine42P13) (combine fine42P14 fine42P15))))
#print axioms fine42

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
