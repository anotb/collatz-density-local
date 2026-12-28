module
public import D37RidgeScore
public import D37ReweightPanel
public import D37ReweightVisit40
public import D37SummitEntrance
public import D37SummitVisit
public import D37PoolClear

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.RidgeCount
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal.Fold.Header Seed.Fluctuation


theorem variance : Seed.Noise Slope.relaxed :=
  Slope.noise Pool.budget_four Pool.accepted

theorem visits {p : ℕ} (hp : p ≤ 27957) :
    TerminalVisits (Calendar.Raised.Pass 0) (63441+p) (63832+p) 19999 :=
  Calendar.Earlier.visits hp
    (Calendar.Reweight40.closed _root_.CollatzLocal.VectorRoot.Sweep.Panel.reweighted
      (by decide) (by decide))


theorem full (src : Source.Contact.Secondary.Table)
    (c : ∀ E, Stage.Comparisons (Stage.Target E))
    (g : Summit.Geometry) {T : ℕ} (hl : 3458 ≤ T) (hh : T ≤ 15734) (hf : Full T 50 87)
    {N : ℕ} (hn : 4 ≤ N) :
    N ≤ 2^(49841+T) * (clockBand N).card := by
  have hp : 12223+T ≤ 27957 := by omega
  rw [show 49841+T=37618+(12223+T) by omega]
  exact count (p:=12223+T) (transfer src) c (Summit.uniform g variance hf)
    (by decide) (by omega) (visits hp) (by omega) hp hn

#print axioms variance
#print axioms visits
#print axioms full
end CollatzLocal.Narrow.DensityRoute.Port.RidgeCount
end
