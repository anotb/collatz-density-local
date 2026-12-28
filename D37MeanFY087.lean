module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine87P0 : ∀ i < 512, Fine profile (712704+i) := by decide +kernel
private theorem fine87P1 : ∀ i < 512, Fine profile (713216+i) := by decide +kernel
private theorem fine87P2 : ∀ i < 512, Fine profile (713728+i) := by decide +kernel
private theorem fine87P3 : ∀ i < 512, Fine profile (714240+i) := by decide +kernel
private theorem fine87P4 : ∀ i < 512, Fine profile (714752+i) := by decide +kernel
private theorem fine87P5 : ∀ i < 512, Fine profile (715264+i) := by decide +kernel
private theorem fine87P6 : ∀ i < 512, Fine profile (715776+i) := by decide +kernel
private theorem fine87P7 : ∀ i < 512, Fine profile (716288+i) := by decide +kernel
private theorem fine87P8 : ∀ i < 512, Fine profile (716800+i) := by decide +kernel
private theorem fine87P9 : ∀ i < 512, Fine profile (717312+i) := by decide +kernel
private theorem fine87P10 : ∀ i < 512, Fine profile (717824+i) := by decide +kernel
private theorem fine87P11 : ∀ i < 512, Fine profile (718336+i) := by decide +kernel
private theorem fine87P12 : ∀ i < 512, Fine profile (718848+i) := by decide +kernel
private theorem fine87P13 : ∀ i < 512, Fine profile (719360+i) := by decide +kernel
private theorem fine87P14 : ∀ i < 512, Fine profile (719872+i) := by decide +kernel
private theorem fine87P15 : ∀ i < 512, Fine profile (720384+i) := by decide +kernel
theorem fine87 : ∀ i < 8192, Fine profile (712704+i) :=
  (combine (combine (combine (combine fine87P0 fine87P1) (combine fine87P2 fine87P3)) (combine (combine fine87P4 fine87P5) (combine fine87P6 fine87P7))) (combine (combine (combine fine87P8 fine87P9) (combine fine87P10 fine87P11)) (combine (combine fine87P12 fine87P13) (combine fine87P14 fine87P15))))
#print axioms fine87

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
