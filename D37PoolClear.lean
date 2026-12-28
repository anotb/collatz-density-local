module
public import D37PoolQuotes
public import D37PoolAll
public import D37PoolBudget
public import D37PanelConclude

/-! With the same frequency for the calendar and the variance, the latter uses only the first twenty clipped rows. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Five _root_.CollatzLocal.Narrow.Slide
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000


theorem budget_four : Ramp.Weighted 4 := by
  intro z hz hu
  exact (VectorRoot.Sweep.Panel.exact_budget z hz hu).trans (by norm_num)

theorem accepted : Quotes := quotes PoolRaw.rows

theorem estimate : Seed.Noise relaxed := noise budget_four accepted

theorem exact_scale : relaxed.sigma = 137897 := rfl

#print axioms budget_four
#print axioms accepted
#print axioms estimate
#print axioms exact_scale
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
