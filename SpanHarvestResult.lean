module
public import DuskSupportHail
public import SpanPetalLaw
public import D37DeltaIceHailResult
public import SpanHarvestLong
public import SpanHarvestConfirm

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard

set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000


open Summit (Cell)
theorem checks : SpanPetal.Checks choice book Hail.L18.f 11564 7130 :=
  ⟨complete,bases,rows⟩

/-- A 17-per-million header loss suffices after the new counts. -/
theorem result {T n : ℕ} (hc : SpanPetal.Masks choice) (geo : Slim.Geometry)
    (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n) :
    Cell (Long.native T (Calendar.Raised.Pass 0)) 1560 37 1543 1594668 := by
  have init (i : ℕ) (hi : i ≤ 11564) :
      Lite.Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (Hail.L18.f i) := by
    have q := DuskSupport.reach (a:=Hail.family) (y:=Hail.added) geo hf hn rfl Hail.entries
      certified.shapes Hail.longRows (j:=i) (by change i < 1627+9938; omega)
    exact q
  have h := SpanPetal.derive checks (Summit.advance _ 1560) (SpanPetal.route hc _) init
    (j:=8744) (by decide)
  unfold Lite.Valid at h
  rw [finish.1,finish.2.1] at h
  exact Summit.advance _ _ h (Nat.le_refl _) (by decide) finish.2.2
#print axioms checks
#print axioms result
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
