module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine27P0 : ∀ i < 512, Fine profile (221184+i) := by decide +kernel
private theorem fine27P1 : ∀ i < 512, Fine profile (221696+i) := by decide +kernel
private theorem fine27P2 : ∀ i < 512, Fine profile (222208+i) := by decide +kernel
private theorem fine27P3 : ∀ i < 512, Fine profile (222720+i) := by decide +kernel
private theorem fine27P4 : ∀ i < 512, Fine profile (223232+i) := by decide +kernel
private theorem fine27P5 : ∀ i < 512, Fine profile (223744+i) := by decide +kernel
private theorem fine27P6 : ∀ i < 512, Fine profile (224256+i) := by decide +kernel
private theorem fine27P7 : ∀ i < 512, Fine profile (224768+i) := by decide +kernel
private theorem fine27P8 : ∀ i < 512, Fine profile (225280+i) := by decide +kernel
private theorem fine27P9 : ∀ i < 512, Fine profile (225792+i) := by decide +kernel
private theorem fine27P10 : ∀ i < 512, Fine profile (226304+i) := by decide +kernel
private theorem fine27P11 : ∀ i < 512, Fine profile (226816+i) := by decide +kernel
private theorem fine27P12 : ∀ i < 512, Fine profile (227328+i) := by decide +kernel
private theorem fine27P13 : ∀ i < 512, Fine profile (227840+i) := by decide +kernel
private theorem fine27P14 : ∀ i < 512, Fine profile (228352+i) := by decide +kernel
private theorem fine27P15 : ∀ i < 512, Fine profile (228864+i) := by decide +kernel
theorem fine27 : ∀ i < 8192, Fine profile (221184+i) :=
  (combine (combine (combine (combine fine27P0 fine27P1) (combine fine27P2 fine27P3)) (combine (combine fine27P4 fine27P5) (combine fine27P6 fine27P7))) (combine (combine (combine fine27P8 fine27P9) (combine fine27P10 fine27P11)) (combine (combine fine27P12 fine27P13) (combine fine27P14 fine27P15))))
#print axioms fine27

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
