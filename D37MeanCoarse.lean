module
public import D37MeanFine

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem cellsP0 : ∀ i < 512, Coarse (0+i) := by decide +kernel
private theorem cellsP1 : ∀ i < 512, Coarse (512+i) := by decide +kernel
private theorem cellsP2 : ∀ i < 512, Coarse (1024+i) := by decide +kernel
private theorem cellsP3 : ∀ i < 512, Coarse (1536+i) := by decide +kernel
private theorem cellsP4 : ∀ i < 512, Coarse (2048+i) := by decide +kernel
private theorem cellsP5 : ∀ i < 512, Coarse (2560+i) := by decide +kernel
private theorem cellsP6 : ∀ i < 512, Coarse (3072+i) := by decide +kernel
private theorem cellsP7 : ∀ i < 512, Coarse (3584+i) := by decide +kernel
private theorem cellsP8 : ∀ i < 512, Coarse (4096+i) := by decide +kernel
private theorem cellsP9 : ∀ i < 512, Coarse (4608+i) := by decide +kernel
private theorem cellsP10 : ∀ i < 512, Coarse (5120+i) := by decide +kernel
private theorem cellsP11 : ∀ i < 512, Coarse (5632+i) := by decide +kernel
private theorem cellsP12 : ∀ i < 512, Coarse (6144+i) := by decide +kernel
private theorem cellsP13 : ∀ i < 512, Coarse (6656+i) := by decide +kernel
private theorem cellsP14 : ∀ i < 512, Coarse (7168+i) := by decide +kernel
private theorem cellsP15 : ∀ i < 512, Coarse (7680+i) := by decide +kernel
private theorem cellsP16 : ∀ i < 512, Coarse (8192+i) := by decide +kernel
private theorem cellsP17 : ∀ i < 512, Coarse (8704+i) := by decide +kernel
private theorem cellsP18 : ∀ i < 512, Coarse (9216+i) := by decide +kernel
private theorem cellsP19 : ∀ i < 512, Coarse (9728+i) := by decide +kernel
private theorem cellsP20 : ∀ i < 512, Coarse (10240+i) := by decide +kernel
private theorem cellsP21 : ∀ i < 512, Coarse (10752+i) := by decide +kernel
private theorem cellsP22 : ∀ i < 512, Coarse (11264+i) := by decide +kernel
private theorem cellsP23 : ∀ i < 512, Coarse (11776+i) := by decide +kernel
private theorem cellsP24 : ∀ i < 512, Coarse (12288+i) := by decide +kernel
private theorem cellsP25 : ∀ i < 512, Coarse (12800+i) := by decide +kernel
private theorem cellsP26 : ∀ i < 512, Coarse (13312+i) := by decide +kernel
private theorem cellsP27 : ∀ i < 512, Coarse (13824+i) := by decide +kernel
theorem cells : ∀ i < 14336, Coarse (0+i) :=
  (combine (combine (combine (combine cellsP0 (combine cellsP1 cellsP2)) (combine (combine cellsP3 cellsP4) (combine cellsP5 cellsP6))) (combine (combine cellsP7 (combine cellsP8 cellsP9)) (combine (combine cellsP10 cellsP11) (combine cellsP12 cellsP13)))) (combine (combine (combine cellsP14 (combine cellsP15 cellsP16)) (combine (combine cellsP17 cellsP18) (combine cellsP19 cellsP20))) (combine (combine cellsP21 (combine cellsP22 cellsP23)) (combine (combine cellsP24 cellsP25) (combine cellsP26 cellsP27)))))
#print axioms cells

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
