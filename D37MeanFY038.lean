module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine38P0 : ∀ i < 512, Fine profile (311296+i) := by decide +kernel
private theorem fine38P1 : ∀ i < 512, Fine profile (311808+i) := by decide +kernel
private theorem fine38P2 : ∀ i < 512, Fine profile (312320+i) := by decide +kernel
private theorem fine38P3 : ∀ i < 512, Fine profile (312832+i) := by decide +kernel
private theorem fine38P4 : ∀ i < 512, Fine profile (313344+i) := by decide +kernel
private theorem fine38P5 : ∀ i < 512, Fine profile (313856+i) := by decide +kernel
private theorem fine38P6 : ∀ i < 512, Fine profile (314368+i) := by decide +kernel
private theorem fine38P7 : ∀ i < 512, Fine profile (314880+i) := by decide +kernel
private theorem fine38P8 : ∀ i < 512, Fine profile (315392+i) := by decide +kernel
private theorem fine38P9 : ∀ i < 512, Fine profile (315904+i) := by decide +kernel
private theorem fine38P10 : ∀ i < 512, Fine profile (316416+i) := by decide +kernel
private theorem fine38P11 : ∀ i < 512, Fine profile (316928+i) := by decide +kernel
private theorem fine38P12 : ∀ i < 512, Fine profile (317440+i) := by decide +kernel
private theorem fine38P13 : ∀ i < 512, Fine profile (317952+i) := by decide +kernel
private theorem fine38P14 : ∀ i < 512, Fine profile (318464+i) := by decide +kernel
private theorem fine38P15 : ∀ i < 512, Fine profile (318976+i) := by decide +kernel
theorem fine38 : ∀ i < 8192, Fine profile (311296+i) :=
  (combine (combine (combine (combine fine38P0 fine38P1) (combine fine38P2 fine38P3)) (combine (combine fine38P4 fine38P5) (combine fine38P6 fine38P7))) (combine (combine (combine fine38P8 fine38P9) (combine fine38P10 fine38P11)) (combine (combine fine38P12 fine38P13) (combine fine38P14 fine38P15))))
#print axioms fine38

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
