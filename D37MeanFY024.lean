module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine24P0 : ∀ i < 512, Fine profile (196608+i) := by decide +kernel
private theorem fine24P1 : ∀ i < 512, Fine profile (197120+i) := by decide +kernel
private theorem fine24P2 : ∀ i < 512, Fine profile (197632+i) := by decide +kernel
private theorem fine24P3 : ∀ i < 512, Fine profile (198144+i) := by decide +kernel
private theorem fine24P4 : ∀ i < 512, Fine profile (198656+i) := by decide +kernel
private theorem fine24P5 : ∀ i < 512, Fine profile (199168+i) := by decide +kernel
private theorem fine24P6 : ∀ i < 512, Fine profile (199680+i) := by decide +kernel
private theorem fine24P7 : ∀ i < 512, Fine profile (200192+i) := by decide +kernel
private theorem fine24P8 : ∀ i < 512, Fine profile (200704+i) := by decide +kernel
private theorem fine24P9 : ∀ i < 512, Fine profile (201216+i) := by decide +kernel
private theorem fine24P10 : ∀ i < 512, Fine profile (201728+i) := by decide +kernel
private theorem fine24P11 : ∀ i < 512, Fine profile (202240+i) := by decide +kernel
private theorem fine24P12 : ∀ i < 512, Fine profile (202752+i) := by decide +kernel
private theorem fine24P13 : ∀ i < 512, Fine profile (203264+i) := by decide +kernel
private theorem fine24P14 : ∀ i < 512, Fine profile (203776+i) := by decide +kernel
private theorem fine24P15 : ∀ i < 512, Fine profile (204288+i) := by decide +kernel
theorem fine24 : ∀ i < 8192, Fine profile (196608+i) :=
  (combine (combine (combine (combine fine24P0 fine24P1) (combine fine24P2 fine24P3)) (combine (combine fine24P4 fine24P5) (combine fine24P6 fine24P7))) (combine (combine (combine fine24P8 fine24P9) (combine fine24P10 fine24P11)) (combine (combine fine24P12 fine24P13) (combine fine24P14 fine24P15))))
#print axioms fine24

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
