module
public import FanRiverRoute
public import D37DeltaClockWide
public import D37DurationFloor
public import D37DeltaWinterFloorCost

/-! Use the certified small odd deadline, duration test, and Wide support. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.PowerLift
open Finset Port

theorem river_ready (ev : River.Evidence) (l B h R : ℕ) (bad : Finset ℕ)
    (hb : 23000 ≤ B) (hu : B ≤ 34000) (hh : h+21 ≤ B) (hp : 7*B ≤ 100*h)
    (hr : 9*B ≤ 2*R) (hm : 3^l ≤ 2^B)
    (hd : Stage.fraction l bad ≤ 1/2^(h+4)) :
    ∃ S : Finset ℕ, SameAge S ∧ 5 ≤ 6*(2:ℚ)^(h+21)*mass S ∧
      ∀ x ∈ S, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
        x%3^l ∉ bad ∧ ∃ i ≤ R, collatzAccel^[i] x = 1 :=
  river_of ev DeltaClockWide.available _root_.CollatzLocal.WinterFloor.low
    _root_.CollatzLocal.DurCheck.rows.profile l B h R bad hb hu hh hp hr hm hd

#print axioms river_ready
end CollatzLocal.Narrow.DensityRoute.PowerLift
end
