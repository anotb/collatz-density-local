module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine40P0 : ∀ i < 512, Fine profile (327680+i) := by decide +kernel
private theorem fine40P1 : ∀ i < 512, Fine profile (328192+i) := by decide +kernel
private theorem fine40P2 : ∀ i < 512, Fine profile (328704+i) := by decide +kernel
private theorem fine40P3 : ∀ i < 512, Fine profile (329216+i) := by decide +kernel
private theorem fine40P4 : ∀ i < 512, Fine profile (329728+i) := by decide +kernel
private theorem fine40P5 : ∀ i < 512, Fine profile (330240+i) := by decide +kernel
private theorem fine40P6 : ∀ i < 512, Fine profile (330752+i) := by decide +kernel
private theorem fine40P7 : ∀ i < 512, Fine profile (331264+i) := by decide +kernel
private theorem fine40P8 : ∀ i < 512, Fine profile (331776+i) := by decide +kernel
private theorem fine40P9 : ∀ i < 512, Fine profile (332288+i) := by decide +kernel
private theorem fine40P10 : ∀ i < 512, Fine profile (332800+i) := by decide +kernel
private theorem fine40P11 : ∀ i < 512, Fine profile (333312+i) := by decide +kernel
private theorem fine40P12 : ∀ i < 512, Fine profile (333824+i) := by decide +kernel
private theorem fine40P13 : ∀ i < 512, Fine profile (334336+i) := by decide +kernel
private theorem fine40P14 : ∀ i < 512, Fine profile (334848+i) := by decide +kernel
private theorem fine40P15 : ∀ i < 512, Fine profile (335360+i) := by decide +kernel
theorem fine40 : ∀ i < 8192, Fine profile (327680+i) :=
  (combine (combine (combine (combine fine40P0 fine40P1) (combine fine40P2 fine40P3)) (combine (combine fine40P4 fine40P5) (combine fine40P6 fine40P7))) (combine (combine (combine fine40P8 fine40P9) (combine fine40P10 fine40P11)) (combine (combine fine40P12 fine40P13) (combine fine40P14 fine40P15))))
#print axioms fine40

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
