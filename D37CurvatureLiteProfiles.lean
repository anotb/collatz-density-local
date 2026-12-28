module
public import D37CurvatureLite
public import D37Strategy
public import D37OpenLiteMachine

/-! All 133 frozen schedules, with the terminal correction dictionary
kept as an explicit separate physical input. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman

theorem angular : Opening.Angular := @expand

theorem profiles (avail : Header.Terminal) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 133 → Lite.Encoded (Lite.profile i) :=
  Opening.all_profiles avail angular Strategy.game

#print axioms angular
#print axioms profiles
end CollatzLocal.Narrow.DensityRoute.Port.Bellman
end
