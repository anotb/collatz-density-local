module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine49P0 : ∀ i < 512, Fine profile (401408+i) := by decide +kernel
private theorem fine49P1 : ∀ i < 512, Fine profile (401920+i) := by decide +kernel
private theorem fine49P2 : ∀ i < 512, Fine profile (402432+i) := by decide +kernel
private theorem fine49P3 : ∀ i < 512, Fine profile (402944+i) := by decide +kernel
private theorem fine49P4 : ∀ i < 512, Fine profile (403456+i) := by decide +kernel
private theorem fine49P5 : ∀ i < 512, Fine profile (403968+i) := by decide +kernel
private theorem fine49P6 : ∀ i < 512, Fine profile (404480+i) := by decide +kernel
private theorem fine49P7 : ∀ i < 512, Fine profile (404992+i) := by decide +kernel
private theorem fine49P8 : ∀ i < 512, Fine profile (405504+i) := by decide +kernel
private theorem fine49P9 : ∀ i < 512, Fine profile (406016+i) := by decide +kernel
private theorem fine49P10 : ∀ i < 512, Fine profile (406528+i) := by decide +kernel
private theorem fine49P11 : ∀ i < 512, Fine profile (407040+i) := by decide +kernel
private theorem fine49P12 : ∀ i < 512, Fine profile (407552+i) := by decide +kernel
private theorem fine49P13 : ∀ i < 512, Fine profile (408064+i) := by decide +kernel
private theorem fine49P14 : ∀ i < 512, Fine profile (408576+i) := by decide +kernel
private theorem fine49P15 : ∀ i < 512, Fine profile (409088+i) := by decide +kernel
theorem fine49 : ∀ i < 8192, Fine profile (401408+i) :=
  (combine (combine (combine (combine fine49P0 fine49P1) (combine fine49P2 fine49P3)) (combine (combine fine49P4 fine49P5) (combine fine49P6 fine49P7))) (combine (combine (combine fine49P8 fine49P9) (combine fine49P10 fine49P11)) (combine (combine fine49P12 fine49P13) (combine fine49P14 fine49P15))))
#print axioms fine49

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
