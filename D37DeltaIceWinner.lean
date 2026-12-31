module
public import D37DeltaIceCompleted
public import D37DeltaIceLaw
public import D37DeltaWinterBloomComplete

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.IceBook
open IceFlower Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000


open _root_.CollatzLocal.Fold.Header

theorem pass : Checks book q18Cell 7869 6810 :=
  ⟨certified.shapes, starting, completed⟩

theorem winner {T : ℕ} (geo : Slim.Geometry) (hf : Full T 50 87) :
    Summit.Cell (Long.native T (Calendar.Raised.Pass 0)) 1560 37 1761 1604529 := by
  have ha (j : ℕ) (hj : j ≤ 7869) :
      Lite.Valid (Summit.Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (q18Cell j) :=
    support geo hf certified (j:=j) (hj.trans_lt (by decide))
  have h := derive pass (Summit.advance _ 1560) (IceFlower.route _) ha (j:=9318) (by decide)
  unfold Lite.Valid at h
  rw [finish.1,finish.2.1] at h
  exact Summit.advance _ _ h (Nat.le_refl _) (by decide) finish.2.2

#print axioms pass
#print axioms winner
end CollatzLocal.Narrow.DensityRoute.Port.IceBook
end
