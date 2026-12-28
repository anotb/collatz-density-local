module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine2P0 : ∀ i < 512, Fine profile (16384+i) := by decide +kernel
private theorem fine2P1 : ∀ i < 512, Fine profile (16896+i) := by decide +kernel
private theorem fine2P2 : ∀ i < 512, Fine profile (17408+i) := by decide +kernel
private theorem fine2P3 : ∀ i < 512, Fine profile (17920+i) := by decide +kernel
private theorem fine2P4 : ∀ i < 512, Fine profile (18432+i) := by decide +kernel
private theorem fine2P5 : ∀ i < 512, Fine profile (18944+i) := by decide +kernel
private theorem fine2P6 : ∀ i < 512, Fine profile (19456+i) := by decide +kernel
private theorem fine2P7 : ∀ i < 512, Fine profile (19968+i) := by decide +kernel
private theorem fine2P8 : ∀ i < 512, Fine profile (20480+i) := by decide +kernel
private theorem fine2P9 : ∀ i < 512, Fine profile (20992+i) := by decide +kernel
private theorem fine2P10 : ∀ i < 512, Fine profile (21504+i) := by decide +kernel
private theorem fine2P11 : ∀ i < 512, Fine profile (22016+i) := by decide +kernel
private theorem fine2P12 : ∀ i < 512, Fine profile (22528+i) := by decide +kernel
private theorem fine2P13 : ∀ i < 512, Fine profile (23040+i) := by decide +kernel
private theorem fine2P14 : ∀ i < 512, Fine profile (23552+i) := by decide +kernel
private theorem fine2P15 : ∀ i < 512, Fine profile (24064+i) := by decide +kernel
theorem fine2 : ∀ i < 8192, Fine profile (16384+i) :=
  (combine (combine (combine (combine fine2P0 fine2P1) (combine fine2P2 fine2P3)) (combine (combine fine2P4 fine2P5) (combine fine2P6 fine2P7))) (combine (combine (combine fine2P8 fine2P9) (combine fine2P10 fine2P11)) (combine (combine fine2P12 fine2P13) (combine fine2P14 fine2P15))))
#print axioms fine2

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
