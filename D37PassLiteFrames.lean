module
public import D37PassLiteOrder
public import D37StrategyData

/-! Tie all selected strategy frames to their exact opening widths, requested
angular shifts, and physical release clocks. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass

open Bellman

set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def frozenCheck (i : ℕ) : Bool :=
  let p := Lite.profile i
  let m := Lite.mWidth (Lite.old p)
  decide (584 ≤ m ∧ 0 < Strategy.target i) &&
    orderCheck p m (Lite.shift p) (Strategy.target i) 0 0 10 (Strategy.parts i)

theorem frozen_table : Lite.pack frozenCheck 1 133 = true := by decide +kernel

theorem frozen (i : ℕ) (hl : 1 ≤ i) (hu : i ≤ 133) :
    let p := Lite.profile i
    let m := Lite.mWidth (Lite.old p)
    let bs := Strategy.parts i
    0 < Lite.old p ∧ 584 ≤ m ∧ 0 < Strategy.target i ∧
      Fits m (Lite.shift p) (Strategy.target i) 0 bs ∧ Ordered p m 0 0 10 bs := by
  have h := Lite.in_pack frozen_table hl (by omega : i < 1+133)
  simp only [frozenCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨(fit_fields i).2.2.2.2,h.1.1,h.1.2,orderCheck_sound h.2⟩

#print axioms frozen_table
#print axioms frozen
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
