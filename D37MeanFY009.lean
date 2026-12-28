module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine9P0 : ∀ i < 512, Fine profile (73728+i) := by decide +kernel
private theorem fine9P1 : ∀ i < 512, Fine profile (74240+i) := by decide +kernel
private theorem fine9P2 : ∀ i < 512, Fine profile (74752+i) := by decide +kernel
private theorem fine9P3 : ∀ i < 512, Fine profile (75264+i) := by decide +kernel
private theorem fine9P4 : ∀ i < 512, Fine profile (75776+i) := by decide +kernel
private theorem fine9P5 : ∀ i < 512, Fine profile (76288+i) := by decide +kernel
private theorem fine9P6 : ∀ i < 512, Fine profile (76800+i) := by decide +kernel
private theorem fine9P7 : ∀ i < 512, Fine profile (77312+i) := by decide +kernel
private theorem fine9P8 : ∀ i < 512, Fine profile (77824+i) := by decide +kernel
private theorem fine9P9 : ∀ i < 512, Fine profile (78336+i) := by decide +kernel
private theorem fine9P10 : ∀ i < 512, Fine profile (78848+i) := by decide +kernel
private theorem fine9P11 : ∀ i < 512, Fine profile (79360+i) := by decide +kernel
private theorem fine9P12 : ∀ i < 512, Fine profile (79872+i) := by decide +kernel
private theorem fine9P13 : ∀ i < 512, Fine profile (80384+i) := by decide +kernel
private theorem fine9P14 : ∀ i < 512, Fine profile (80896+i) := by decide +kernel
private theorem fine9P15 : ∀ i < 512, Fine profile (81408+i) := by decide +kernel
theorem fine9 : ∀ i < 8192, Fine profile (73728+i) :=
  (combine (combine (combine (combine fine9P0 fine9P1) (combine fine9P2 fine9P3)) (combine (combine fine9P4 fine9P5) (combine fine9P6 fine9P7))) (combine (combine (combine fine9P8 fine9P9) (combine fine9P10 fine9P11)) (combine (combine fine9P12 fine9P13) (combine fine9P14 fine9P15))))
#print axioms fine9

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
