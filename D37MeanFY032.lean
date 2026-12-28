module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine32P0 : ∀ i < 512, Fine profile (262144+i) := by decide +kernel
private theorem fine32P1 : ∀ i < 512, Fine profile (262656+i) := by decide +kernel
private theorem fine32P2 : ∀ i < 512, Fine profile (263168+i) := by decide +kernel
private theorem fine32P3 : ∀ i < 512, Fine profile (263680+i) := by decide +kernel
private theorem fine32P4 : ∀ i < 512, Fine profile (264192+i) := by decide +kernel
private theorem fine32P5 : ∀ i < 512, Fine profile (264704+i) := by decide +kernel
private theorem fine32P6 : ∀ i < 512, Fine profile (265216+i) := by decide +kernel
private theorem fine32P7 : ∀ i < 512, Fine profile (265728+i) := by decide +kernel
private theorem fine32P8 : ∀ i < 512, Fine profile (266240+i) := by decide +kernel
private theorem fine32P9 : ∀ i < 512, Fine profile (266752+i) := by decide +kernel
private theorem fine32P10 : ∀ i < 512, Fine profile (267264+i) := by decide +kernel
private theorem fine32P11 : ∀ i < 512, Fine profile (267776+i) := by decide +kernel
private theorem fine32P12 : ∀ i < 512, Fine profile (268288+i) := by decide +kernel
private theorem fine32P13 : ∀ i < 512, Fine profile (268800+i) := by decide +kernel
private theorem fine32P14 : ∀ i < 512, Fine profile (269312+i) := by decide +kernel
private theorem fine32P15 : ∀ i < 512, Fine profile (269824+i) := by decide +kernel
theorem fine32 : ∀ i < 8192, Fine profile (262144+i) :=
  (combine (combine (combine (combine fine32P0 fine32P1) (combine fine32P2 fine32P3)) (combine (combine fine32P4 fine32P5) (combine fine32P6 fine32P7))) (combine (combine (combine fine32P8 fine32P9) (combine fine32P10 fine32P11)) (combine (combine fine32P12 fine32P13) (combine fine32P14 fine32P15))))
#print axioms fine32

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
