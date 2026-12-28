module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine1P0 : ∀ i < 512, Fine profile (8192+i) := by decide +kernel
private theorem fine1P1 : ∀ i < 512, Fine profile (8704+i) := by decide +kernel
private theorem fine1P2 : ∀ i < 512, Fine profile (9216+i) := by decide +kernel
private theorem fine1P3 : ∀ i < 512, Fine profile (9728+i) := by decide +kernel
private theorem fine1P4 : ∀ i < 512, Fine profile (10240+i) := by decide +kernel
private theorem fine1P5 : ∀ i < 512, Fine profile (10752+i) := by decide +kernel
private theorem fine1P6 : ∀ i < 512, Fine profile (11264+i) := by decide +kernel
private theorem fine1P7 : ∀ i < 512, Fine profile (11776+i) := by decide +kernel
private theorem fine1P8 : ∀ i < 512, Fine profile (12288+i) := by decide +kernel
private theorem fine1P9 : ∀ i < 512, Fine profile (12800+i) := by decide +kernel
private theorem fine1P10 : ∀ i < 512, Fine profile (13312+i) := by decide +kernel
private theorem fine1P11 : ∀ i < 512, Fine profile (13824+i) := by decide +kernel
private theorem fine1P12 : ∀ i < 512, Fine profile (14336+i) := by decide +kernel
private theorem fine1P13 : ∀ i < 512, Fine profile (14848+i) := by decide +kernel
private theorem fine1P14 : ∀ i < 512, Fine profile (15360+i) := by decide +kernel
private theorem fine1P15 : ∀ i < 512, Fine profile (15872+i) := by decide +kernel
theorem fine1 : ∀ i < 8192, Fine profile (8192+i) :=
  (combine (combine (combine (combine fine1P0 fine1P1) (combine fine1P2 fine1P3)) (combine (combine fine1P4 fine1P5) (combine fine1P6 fine1P7))) (combine (combine (combine fine1P8 fine1P9) (combine fine1P10 fine1P11)) (combine (combine fine1P12 fine1P13) (combine fine1P14 fine1P15))))
#print axioms fine1

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
