module
public import D37DeltaIceHailBase
public import D37DeltaIceHailScalar

/-! Separate certificates for the ordinary thresholds and for a band
in which seven tenths of the initial classes meet one tolerance. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hail
open Orchard
open _root_.CollatzLocal.Fold.Header
open Summit (Cell SourceCell advance stairs)
open Lite (Valid Coarse Advance mem_coarse)
open Ladder (shares)
set_option maxRecDepth 17200
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 800000

variable {T i j : ℕ} {w : ℕ → ℕ} {G : Finset ℕ} {a : Family} {ws : List (ℕ → ℕ)}

theorem wideRoot (hf : Full T 50 87)
    (extra : IceSplit.CoarseResult (w 17) 700000) :
    Valid (SourceCell w (Long.native T (Calendar.Raised.Pass 0)) 17) (hot.f 0) := by
  unfold Valid
  rw [hotFirst.1,hotFirst.2.1,hotFirst.2.2]
  exact base hf scale extra

theorem wideKnown (hf : Full T 50 87)
    (extra : IceSplit.CoarseResult (w 17) 700000)
    (hj : j ≤ hot.initial+hot.size-1) :
    Valid (SourceCell w (Long.native T (Calendar.Raised.Pass 0)) 17) (hot.f j) := by
  let G := Long.native T (Calendar.Raised.Pass 0)
  have hc : Advance (SourceCell w G 17) := advance (Coarse G 340 (w 17)) 340
  refine IceBud.deriveDirect (A:=hot) shortSound hotRows hc (IceBud.route _) ?_ ?_
  · intro j hj
    change j < 1 at hj
    rw [show j=0 by omega]
    exact wideRoot hf extra
  · change j ≤ 1+2956-1 at hj
    change j < 1+2956
    omega

#print axioms wideRoot
#print axioms wideKnown
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
