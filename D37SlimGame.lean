module
public import D37SlimBlock3
public import D37CurvatureLiteCheck

/-! Generated from the additional schedules by Lite/Pilot. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman.SlimSet
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


theorem game (i : Nat) (hl : 1 ≤ i) (hu : i ≤ 97) : Game (frames (parts i)) 0 (target i) := by
  have hr := replies (i-1) (by omega)
  have ha := aligned (i-1) (by omega)
  rw [Nat.sub_add_cancel hl] at hr ha
  rw [← ha]
  exact Tape.game step26083 hr

#print axioms game
end CollatzLocal.Narrow.DensityRoute.Port.Bellman.SlimSet
end
