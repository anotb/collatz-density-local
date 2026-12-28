module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine59P0 : ∀ i < 512, Fine profile (483328+i) := by decide +kernel
private theorem fine59P1 : ∀ i < 512, Fine profile (483840+i) := by decide +kernel
private theorem fine59P2 : ∀ i < 512, Fine profile (484352+i) := by decide +kernel
private theorem fine59P3 : ∀ i < 512, Fine profile (484864+i) := by decide +kernel
private theorem fine59P4 : ∀ i < 512, Fine profile (485376+i) := by decide +kernel
private theorem fine59P5 : ∀ i < 512, Fine profile (485888+i) := by decide +kernel
private theorem fine59P6 : ∀ i < 512, Fine profile (486400+i) := by decide +kernel
private theorem fine59P7 : ∀ i < 512, Fine profile (486912+i) := by decide +kernel
private theorem fine59P8 : ∀ i < 512, Fine profile (487424+i) := by decide +kernel
private theorem fine59P9 : ∀ i < 512, Fine profile (487936+i) := by decide +kernel
private theorem fine59P10 : ∀ i < 512, Fine profile (488448+i) := by decide +kernel
private theorem fine59P11 : ∀ i < 512, Fine profile (488960+i) := by decide +kernel
private theorem fine59P12 : ∀ i < 512, Fine profile (489472+i) := by decide +kernel
private theorem fine59P13 : ∀ i < 512, Fine profile (489984+i) := by decide +kernel
private theorem fine59P14 : ∀ i < 512, Fine profile (490496+i) := by decide +kernel
private theorem fine59P15 : ∀ i < 512, Fine profile (491008+i) := by decide +kernel
theorem fine59 : ∀ i < 8192, Fine profile (483328+i) :=
  (combine (combine (combine (combine fine59P0 fine59P1) (combine fine59P2 fine59P3)) (combine (combine fine59P4 fine59P5) (combine fine59P6 fine59P7))) (combine (combine (combine fine59P8 fine59P9) (combine fine59P10 fine59P11)) (combine (combine fine59P12 fine59P13) (combine fine59P14 fine59P15))))
#print axioms fine59

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
