module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine39P0 : ∀ i < 512, Fine profile (319488+i) := by decide +kernel
private theorem fine39P1 : ∀ i < 512, Fine profile (320000+i) := by decide +kernel
private theorem fine39P2 : ∀ i < 512, Fine profile (320512+i) := by decide +kernel
private theorem fine39P3 : ∀ i < 512, Fine profile (321024+i) := by decide +kernel
private theorem fine39P4 : ∀ i < 512, Fine profile (321536+i) := by decide +kernel
private theorem fine39P5 : ∀ i < 512, Fine profile (322048+i) := by decide +kernel
private theorem fine39P6 : ∀ i < 512, Fine profile (322560+i) := by decide +kernel
private theorem fine39P7 : ∀ i < 512, Fine profile (323072+i) := by decide +kernel
private theorem fine39P8 : ∀ i < 512, Fine profile (323584+i) := by decide +kernel
private theorem fine39P9 : ∀ i < 512, Fine profile (324096+i) := by decide +kernel
private theorem fine39P10 : ∀ i < 512, Fine profile (324608+i) := by decide +kernel
private theorem fine39P11 : ∀ i < 512, Fine profile (325120+i) := by decide +kernel
private theorem fine39P12 : ∀ i < 512, Fine profile (325632+i) := by decide +kernel
private theorem fine39P13 : ∀ i < 512, Fine profile (326144+i) := by decide +kernel
private theorem fine39P14 : ∀ i < 512, Fine profile (326656+i) := by decide +kernel
private theorem fine39P15 : ∀ i < 512, Fine profile (327168+i) := by decide +kernel
theorem fine39 : ∀ i < 8192, Fine profile (319488+i) :=
  (combine (combine (combine (combine fine39P0 fine39P1) (combine fine39P2 fine39P3)) (combine (combine fine39P4 fine39P5) (combine fine39P6 fine39P7))) (combine (combine (combine fine39P8 fine39P9) (combine fine39P10 fine39P11)) (combine (combine fine39P12 fine39P13) (combine fine39P14 fine39P15))))
#print axioms fine39

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
