module
public import D37DeltaIceHailLaw
public import D37DeltaIceHailStart
public import D37DeltaIceHailLong

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hail
open _root_.CollatzLocal.Fold.Header
open Orchard
open Summit (Cell)
set_option maxHeartbeats 44000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 700000

theorem result {T : ℕ} (geo : Slim.Geometry) (hf : Full T 50 87) :
    Cell (Long.native T (Calendar.Raised.Pass 0)) 1560 37 1668 1594668 := by
  have h := reach (a:=family) (y:=added) geo hf rfl entries certified.shapes longRows
    (j:=11564) (by decide)
  change Lite.Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (L18.f 11564) at h
  unfold Lite.Valid at h
  rw [finish.1,finish.2.1] at h
  exact Summit.advance _ _ h (Nat.le_refl _) (by decide) finish.2.2

#print axioms result
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
