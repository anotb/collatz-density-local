module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine61P0 : ∀ i < 512, Fine profile (499712+i) := by decide +kernel
private theorem fine61P1 : ∀ i < 512, Fine profile (500224+i) := by decide +kernel
private theorem fine61P2 : ∀ i < 512, Fine profile (500736+i) := by decide +kernel
private theorem fine61P3 : ∀ i < 512, Fine profile (501248+i) := by decide +kernel
private theorem fine61P4 : ∀ i < 512, Fine profile (501760+i) := by decide +kernel
private theorem fine61P5 : ∀ i < 512, Fine profile (502272+i) := by decide +kernel
private theorem fine61P6 : ∀ i < 512, Fine profile (502784+i) := by decide +kernel
private theorem fine61P7 : ∀ i < 512, Fine profile (503296+i) := by decide +kernel
private theorem fine61P8 : ∀ i < 512, Fine profile (503808+i) := by decide +kernel
private theorem fine61P9 : ∀ i < 512, Fine profile (504320+i) := by decide +kernel
private theorem fine61P10 : ∀ i < 512, Fine profile (504832+i) := by decide +kernel
private theorem fine61P11 : ∀ i < 512, Fine profile (505344+i) := by decide +kernel
private theorem fine61P12 : ∀ i < 512, Fine profile (505856+i) := by decide +kernel
private theorem fine61P13 : ∀ i < 512, Fine profile (506368+i) := by decide +kernel
private theorem fine61P14 : ∀ i < 512, Fine profile (506880+i) := by decide +kernel
private theorem fine61P15 : ∀ i < 512, Fine profile (507392+i) := by decide +kernel
theorem fine61 : ∀ i < 8192, Fine profile (499712+i) :=
  (combine (combine (combine (combine fine61P0 fine61P1) (combine fine61P2 fine61P3)) (combine (combine fine61P4 fine61P5) (combine fine61P6 fine61P7))) (combine (combine (combine fine61P8 fine61P9) (combine fine61P10 fine61P11)) (combine (combine fine61P12 fine61P13) (combine fine61P14 fine61P15))))
#print axioms fine61

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
