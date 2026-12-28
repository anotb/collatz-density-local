module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine72P0 : ∀ i < 512, Fine profile (589824+i) := by decide +kernel
private theorem fine72P1 : ∀ i < 512, Fine profile (590336+i) := by decide +kernel
private theorem fine72P2 : ∀ i < 512, Fine profile (590848+i) := by decide +kernel
private theorem fine72P3 : ∀ i < 512, Fine profile (591360+i) := by decide +kernel
private theorem fine72P4 : ∀ i < 512, Fine profile (591872+i) := by decide +kernel
private theorem fine72P5 : ∀ i < 512, Fine profile (592384+i) := by decide +kernel
private theorem fine72P6 : ∀ i < 512, Fine profile (592896+i) := by decide +kernel
private theorem fine72P7 : ∀ i < 512, Fine profile (593408+i) := by decide +kernel
private theorem fine72P8 : ∀ i < 512, Fine profile (593920+i) := by decide +kernel
private theorem fine72P9 : ∀ i < 512, Fine profile (594432+i) := by decide +kernel
private theorem fine72P10 : ∀ i < 512, Fine profile (594944+i) := by decide +kernel
private theorem fine72P11 : ∀ i < 512, Fine profile (595456+i) := by decide +kernel
private theorem fine72P12 : ∀ i < 512, Fine profile (595968+i) := by decide +kernel
private theorem fine72P13 : ∀ i < 512, Fine profile (596480+i) := by decide +kernel
private theorem fine72P14 : ∀ i < 512, Fine profile (596992+i) := by decide +kernel
private theorem fine72P15 : ∀ i < 512, Fine profile (597504+i) := by decide +kernel
theorem fine72 : ∀ i < 8192, Fine profile (589824+i) :=
  (combine (combine (combine (combine fine72P0 fine72P1) (combine fine72P2 fine72P3)) (combine (combine fine72P4 fine72P5) (combine fine72P6 fine72P7))) (combine (combine (combine fine72P8 fine72P9) (combine fine72P10 fine72P11)) (combine (combine fine72P12 fine72P13) (combine fine72P14 fine72P15))))
#print axioms fine72

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
