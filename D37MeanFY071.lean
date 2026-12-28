module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine71P0 : ∀ i < 512, Fine profile (581632+i) := by decide +kernel
private theorem fine71P1 : ∀ i < 512, Fine profile (582144+i) := by decide +kernel
private theorem fine71P2 : ∀ i < 512, Fine profile (582656+i) := by decide +kernel
private theorem fine71P3 : ∀ i < 512, Fine profile (583168+i) := by decide +kernel
private theorem fine71P4 : ∀ i < 512, Fine profile (583680+i) := by decide +kernel
private theorem fine71P5 : ∀ i < 512, Fine profile (584192+i) := by decide +kernel
private theorem fine71P6 : ∀ i < 512, Fine profile (584704+i) := by decide +kernel
private theorem fine71P7 : ∀ i < 512, Fine profile (585216+i) := by decide +kernel
private theorem fine71P8 : ∀ i < 512, Fine profile (585728+i) := by decide +kernel
private theorem fine71P9 : ∀ i < 512, Fine profile (586240+i) := by decide +kernel
private theorem fine71P10 : ∀ i < 512, Fine profile (586752+i) := by decide +kernel
private theorem fine71P11 : ∀ i < 512, Fine profile (587264+i) := by decide +kernel
private theorem fine71P12 : ∀ i < 512, Fine profile (587776+i) := by decide +kernel
private theorem fine71P13 : ∀ i < 512, Fine profile (588288+i) := by decide +kernel
private theorem fine71P14 : ∀ i < 512, Fine profile (588800+i) := by decide +kernel
private theorem fine71P15 : ∀ i < 512, Fine profile (589312+i) := by decide +kernel
theorem fine71 : ∀ i < 8192, Fine profile (581632+i) :=
  (combine (combine (combine (combine fine71P0 fine71P1) (combine fine71P2 fine71P3)) (combine (combine fine71P4 fine71P5) (combine fine71P6 fine71P7))) (combine (combine (combine fine71P8 fine71P9) (combine fine71P10 fine71P11)) (combine (combine fine71P12 fine71P13) (combine fine71P14 fine71P15))))
#print axioms fine71

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
