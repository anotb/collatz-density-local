module
public import D37StrategyBlock8
public import D37CurvatureLiteCheck

/-! Generated from the fixed list of 133 Lite profiles by Lite/Numbers. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman.Strategy
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


theorem game (i : Nat) (hl : 1 ≤ i) (hu : i ≤ 133) : Game (frames (parts i)) 0 (target i) := by
  have hr := replies (i-1) (by omega)
  have ha := aligned (i-1) (by omega)
  rw [Nat.sub_add_cancel hl] at hr ha
  rw [← ha]
  exact Tape.game step73030 hr

#print axioms game
end CollatzLocal.Narrow.DensityRoute.Port.Bellman.Strategy
end
