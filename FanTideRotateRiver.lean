module
public import FanRiver
public import FanRiverShort

/-! Expose the same checked source with an explicit calendar. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.PowerLift
open Finset Port

theorem river_short (l B h R : ℕ) (bad : Finset ℕ) (T M X W F : ℕ)
    (hb : 5 ≤ B) (hh : h+21 ≤ B) (hu : R < 2^18)
    (hm : 3^l ≤ 2^B) (hd : Stage.fraction l bad ≤ 1/2^(h+4))
    (ht : T=B-2) (hT : 500≤T) (hX : 40≤X) (hXT : X<T)
    (hW : 241*(T-X+6) ≤ 100*W) (hr : 2530+M+W≤R)
    (hF : F≤100000) (he : 100*F+20000≤89*T)
    (hx : 203200000*20+15036800*X ≤ 1603121*M)
    (hw : 203200000*(B-h+25) ≤ 184000000*T+1603121*M+4163200*X)
    (hf : 203200000*(B-h+20) ≤ 188163200*T+1603121*F) :
    ∃ S : Finset ℕ, SameAge S ∧ 5 ≤ 6*(2:ℚ)^(h+21)*mass S ∧
      ∀ x ∈ S, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
        x%3^l ∉ bad ∧ ∃ i ≤ R, collatzAccel^[i] x = 1 :=
  river_short_of Profile.SeedRise.supply DeltaClockWide.available
    _root_.CollatzLocal.WinterFloor.low _root_.CollatzLocal.DurCheck.rows.profile
    l B h R bad T M X W F hb hh hu hm hd ht hT hX hXT hW hr hF he hx hw hf

#print axioms river_short
end CollatzLocal.Narrow.DensityRoute.PowerLift
end
