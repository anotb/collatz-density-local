module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine36P0 : ∀ i < 512, Fine profile (294912+i) := by decide +kernel
private theorem fine36P1 : ∀ i < 512, Fine profile (295424+i) := by decide +kernel
private theorem fine36P2 : ∀ i < 512, Fine profile (295936+i) := by decide +kernel
private theorem fine36P3 : ∀ i < 512, Fine profile (296448+i) := by decide +kernel
private theorem fine36P4 : ∀ i < 512, Fine profile (296960+i) := by decide +kernel
private theorem fine36P5 : ∀ i < 512, Fine profile (297472+i) := by decide +kernel
private theorem fine36P6 : ∀ i < 512, Fine profile (297984+i) := by decide +kernel
private theorem fine36P7 : ∀ i < 512, Fine profile (298496+i) := by decide +kernel
private theorem fine36P8 : ∀ i < 512, Fine profile (299008+i) := by decide +kernel
private theorem fine36P9 : ∀ i < 512, Fine profile (299520+i) := by decide +kernel
private theorem fine36P10 : ∀ i < 512, Fine profile (300032+i) := by decide +kernel
private theorem fine36P11 : ∀ i < 512, Fine profile (300544+i) := by decide +kernel
private theorem fine36P12 : ∀ i < 512, Fine profile (301056+i) := by decide +kernel
private theorem fine36P13 : ∀ i < 512, Fine profile (301568+i) := by decide +kernel
private theorem fine36P14 : ∀ i < 512, Fine profile (302080+i) := by decide +kernel
private theorem fine36P15 : ∀ i < 512, Fine profile (302592+i) := by decide +kernel
theorem fine36 : ∀ i < 8192, Fine profile (294912+i) :=
  (combine (combine (combine (combine fine36P0 fine36P1) (combine fine36P2 fine36P3)) (combine (combine fine36P4 fine36P5) (combine fine36P6 fine36P7))) (combine (combine (combine fine36P8 fine36P9) (combine fine36P10 fine36P11)) (combine (combine fine36P12 fine36P13) (combine fine36P14 fine36P15))))
#print axioms fine36

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
