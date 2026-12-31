module
public import D37DeltaBloomCrown
public import D37DeltaBloomDataProof

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
open _root_.CollatzLocal.Fold.Header
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 500000

theorem uniform {T : ℕ} (geo : Slim.Geometry) (hf : Full T 50 87) :
    Summit.Cell (Long.native T (Calendar.Raised.Pass 0)) 1560 37 1784 1604529 := by
  have h := support geo hf certified (j:=7869) (by decide)
  unfold Lite.Valid at h
  rw [terminal.1, terminal.2.1] at h
  have hd : 1604529 ≤ Lite.D (series.long.f 7869) := by decide +kernel
  exact Summit.advance _ _ h (Nat.le_refl _) (by decide) hd

#print axioms uniform
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
