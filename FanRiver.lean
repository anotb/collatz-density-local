module
public import FanRiverReady
public import FanSeedRise

/-! One common odd age from the checked 17-trit profile. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.PowerLift
open Finset Port

theorem river (l B h R : ℕ) (bad : Finset ℕ)
    (hb : 23000 ≤ B) (hu : B ≤ 34000) (hh : h+21 ≤ B) (hp : 7*B ≤ 100*h)
    (hr : 9*B ≤ 2*R) (hm : 3^l ≤ 2^B)
    (hd : Stage.fraction l bad ≤ 1/2^(h+4)) :
    ∃ S : Finset ℕ, SameAge S ∧ 5 ≤ 6*(2:ℚ)^(h+21)*mass S ∧
      ∀ x ∈ S, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
        x%3^l ∉ bad ∧ ∃ i ≤ R, collatzAccel^[i] x = 1 :=
  river_ready Profile.SeedRise.supply l B h R bad hb hu hh hp hr hm hd

#print axioms river
end CollatzLocal.Narrow.DensityRoute.PowerLift
end
