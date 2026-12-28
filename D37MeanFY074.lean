module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine74P0 : ∀ i < 512, Fine profile (606208+i) := by decide +kernel
private theorem fine74P1 : ∀ i < 512, Fine profile (606720+i) := by decide +kernel
private theorem fine74P2 : ∀ i < 512, Fine profile (607232+i) := by decide +kernel
private theorem fine74P3 : ∀ i < 512, Fine profile (607744+i) := by decide +kernel
private theorem fine74P4 : ∀ i < 512, Fine profile (608256+i) := by decide +kernel
private theorem fine74P5 : ∀ i < 512, Fine profile (608768+i) := by decide +kernel
private theorem fine74P6 : ∀ i < 512, Fine profile (609280+i) := by decide +kernel
private theorem fine74P7 : ∀ i < 512, Fine profile (609792+i) := by decide +kernel
private theorem fine74P8 : ∀ i < 512, Fine profile (610304+i) := by decide +kernel
private theorem fine74P9 : ∀ i < 512, Fine profile (610816+i) := by decide +kernel
private theorem fine74P10 : ∀ i < 512, Fine profile (611328+i) := by decide +kernel
private theorem fine74P11 : ∀ i < 512, Fine profile (611840+i) := by decide +kernel
private theorem fine74P12 : ∀ i < 512, Fine profile (612352+i) := by decide +kernel
private theorem fine74P13 : ∀ i < 512, Fine profile (612864+i) := by decide +kernel
private theorem fine74P14 : ∀ i < 512, Fine profile (613376+i) := by decide +kernel
private theorem fine74P15 : ∀ i < 512, Fine profile (613888+i) := by decide +kernel
theorem fine74 : ∀ i < 8192, Fine profile (606208+i) :=
  (combine (combine (combine (combine fine74P0 fine74P1) (combine fine74P2 fine74P3)) (combine (combine fine74P4 fine74P5) (combine fine74P6 fine74P7))) (combine (combine (combine fine74P8 fine74P9) (combine fine74P10 fine74P11)) (combine (combine fine74P12 fine74P13) (combine fine74P14 fine74P15))))
#print axioms fine74

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
