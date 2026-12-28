module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine16P0 : ∀ i < 512, Fine profile (131072+i) := by decide +kernel
private theorem fine16P1 : ∀ i < 512, Fine profile (131584+i) := by decide +kernel
private theorem fine16P2 : ∀ i < 512, Fine profile (132096+i) := by decide +kernel
private theorem fine16P3 : ∀ i < 512, Fine profile (132608+i) := by decide +kernel
private theorem fine16P4 : ∀ i < 512, Fine profile (133120+i) := by decide +kernel
private theorem fine16P5 : ∀ i < 512, Fine profile (133632+i) := by decide +kernel
private theorem fine16P6 : ∀ i < 512, Fine profile (134144+i) := by decide +kernel
private theorem fine16P7 : ∀ i < 512, Fine profile (134656+i) := by decide +kernel
private theorem fine16P8 : ∀ i < 512, Fine profile (135168+i) := by decide +kernel
private theorem fine16P9 : ∀ i < 512, Fine profile (135680+i) := by decide +kernel
private theorem fine16P10 : ∀ i < 512, Fine profile (136192+i) := by decide +kernel
private theorem fine16P11 : ∀ i < 512, Fine profile (136704+i) := by decide +kernel
private theorem fine16P12 : ∀ i < 512, Fine profile (137216+i) := by decide +kernel
private theorem fine16P13 : ∀ i < 512, Fine profile (137728+i) := by decide +kernel
private theorem fine16P14 : ∀ i < 512, Fine profile (138240+i) := by decide +kernel
private theorem fine16P15 : ∀ i < 512, Fine profile (138752+i) := by decide +kernel
theorem fine16 : ∀ i < 8192, Fine profile (131072+i) :=
  (combine (combine (combine (combine fine16P0 fine16P1) (combine fine16P2 fine16P3)) (combine (combine fine16P4 fine16P5) (combine fine16P6 fine16P7))) (combine (combine (combine fine16P8 fine16P9) (combine fine16P10 fine16P11)) (combine (combine fine16P12 fine16P13) (combine fine16P14 fine16P15))))
#print axioms fine16

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
