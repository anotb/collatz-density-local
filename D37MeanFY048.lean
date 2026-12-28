module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine48P0 : ∀ i < 512, Fine profile (393216+i) := by decide +kernel
private theorem fine48P1 : ∀ i < 512, Fine profile (393728+i) := by decide +kernel
private theorem fine48P2 : ∀ i < 512, Fine profile (394240+i) := by decide +kernel
private theorem fine48P3 : ∀ i < 512, Fine profile (394752+i) := by decide +kernel
private theorem fine48P4 : ∀ i < 512, Fine profile (395264+i) := by decide +kernel
private theorem fine48P5 : ∀ i < 512, Fine profile (395776+i) := by decide +kernel
private theorem fine48P6 : ∀ i < 512, Fine profile (396288+i) := by decide +kernel
private theorem fine48P7 : ∀ i < 512, Fine profile (396800+i) := by decide +kernel
private theorem fine48P8 : ∀ i < 512, Fine profile (397312+i) := by decide +kernel
private theorem fine48P9 : ∀ i < 512, Fine profile (397824+i) := by decide +kernel
private theorem fine48P10 : ∀ i < 512, Fine profile (398336+i) := by decide +kernel
private theorem fine48P11 : ∀ i < 512, Fine profile (398848+i) := by decide +kernel
private theorem fine48P12 : ∀ i < 512, Fine profile (399360+i) := by decide +kernel
private theorem fine48P13 : ∀ i < 512, Fine profile (399872+i) := by decide +kernel
private theorem fine48P14 : ∀ i < 512, Fine profile (400384+i) := by decide +kernel
private theorem fine48P15 : ∀ i < 512, Fine profile (400896+i) := by decide +kernel
theorem fine48 : ∀ i < 8192, Fine profile (393216+i) :=
  (combine (combine (combine (combine fine48P0 fine48P1) (combine fine48P2 fine48P3)) (combine (combine fine48P4 fine48P5) (combine fine48P6 fine48P7))) (combine (combine (combine fine48P8 fine48P9) (combine fine48P10 fine48P11)) (combine (combine fine48P12 fine48P13) (combine fine48P14 fine48P15))))
#print axioms fine48

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
