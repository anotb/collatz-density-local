module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine84P0 : ∀ i < 512, Fine profile (688128+i) := by decide +kernel
private theorem fine84P1 : ∀ i < 512, Fine profile (688640+i) := by decide +kernel
private theorem fine84P2 : ∀ i < 512, Fine profile (689152+i) := by decide +kernel
private theorem fine84P3 : ∀ i < 512, Fine profile (689664+i) := by decide +kernel
private theorem fine84P4 : ∀ i < 512, Fine profile (690176+i) := by decide +kernel
private theorem fine84P5 : ∀ i < 512, Fine profile (690688+i) := by decide +kernel
private theorem fine84P6 : ∀ i < 512, Fine profile (691200+i) := by decide +kernel
private theorem fine84P7 : ∀ i < 512, Fine profile (691712+i) := by decide +kernel
private theorem fine84P8 : ∀ i < 512, Fine profile (692224+i) := by decide +kernel
private theorem fine84P9 : ∀ i < 512, Fine profile (692736+i) := by decide +kernel
private theorem fine84P10 : ∀ i < 512, Fine profile (693248+i) := by decide +kernel
private theorem fine84P11 : ∀ i < 512, Fine profile (693760+i) := by decide +kernel
private theorem fine84P12 : ∀ i < 512, Fine profile (694272+i) := by decide +kernel
private theorem fine84P13 : ∀ i < 512, Fine profile (694784+i) := by decide +kernel
private theorem fine84P14 : ∀ i < 512, Fine profile (695296+i) := by decide +kernel
private theorem fine84P15 : ∀ i < 512, Fine profile (695808+i) := by decide +kernel
theorem fine84 : ∀ i < 8192, Fine profile (688128+i) :=
  (combine (combine (combine (combine fine84P0 fine84P1) (combine fine84P2 fine84P3)) (combine (combine fine84P4 fine84P5) (combine fine84P6 fine84P7))) (combine (combine (combine fine84P8 fine84P9) (combine fine84P10 fine84P11)) (combine (combine fine84P12 fine84P13) (combine fine84P14 fine84P15))))
#print axioms fine84

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
