module
public import D37MeanTable

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem fine67P0 : ∀ i < 512, Fine profile (548864+i) := by decide +kernel
private theorem fine67P1 : ∀ i < 512, Fine profile (549376+i) := by decide +kernel
private theorem fine67P2 : ∀ i < 512, Fine profile (549888+i) := by decide +kernel
private theorem fine67P3 : ∀ i < 512, Fine profile (550400+i) := by decide +kernel
private theorem fine67P4 : ∀ i < 512, Fine profile (550912+i) := by decide +kernel
private theorem fine67P5 : ∀ i < 512, Fine profile (551424+i) := by decide +kernel
private theorem fine67P6 : ∀ i < 512, Fine profile (551936+i) := by decide +kernel
private theorem fine67P7 : ∀ i < 512, Fine profile (552448+i) := by decide +kernel
private theorem fine67P8 : ∀ i < 512, Fine profile (552960+i) := by decide +kernel
private theorem fine67P9 : ∀ i < 512, Fine profile (553472+i) := by decide +kernel
private theorem fine67P10 : ∀ i < 512, Fine profile (553984+i) := by decide +kernel
private theorem fine67P11 : ∀ i < 512, Fine profile (554496+i) := by decide +kernel
private theorem fine67P12 : ∀ i < 512, Fine profile (555008+i) := by decide +kernel
private theorem fine67P13 : ∀ i < 512, Fine profile (555520+i) := by decide +kernel
private theorem fine67P14 : ∀ i < 512, Fine profile (556032+i) := by decide +kernel
private theorem fine67P15 : ∀ i < 512, Fine profile (556544+i) := by decide +kernel
theorem fine67 : ∀ i < 8192, Fine profile (548864+i) :=
  (combine (combine (combine (combine fine67P0 fine67P1) (combine fine67P2 fine67P3)) (combine (combine fine67P4 fine67P5) (combine fine67P6 fine67P7))) (combine (combine (combine fine67P8 fine67P9) (combine fine67P10 fine67P11)) (combine (combine fine67P12 fine67P13) (combine fine67P14 fine67P15))))
#print axioms fine67

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
