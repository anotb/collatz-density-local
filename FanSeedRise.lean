module
public import FanSeedRiseRate
public import FanSeedRiseRing
public import FanSeedRiseMass
public import FanSeedRiseCover


/-! The finite profile, with each packed comparison discharged. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile.SeedRise
open _root_.CollatzLocal.Frugal.Rise.Gain _root_.CollatzLocal.Frugal.Rise.Gain.Books _root_.CollatzLocal.Frugal.Rise.Gain.Books.Account
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

theorem supply : ∃ T : ℕ → ℕ, Checked rule T ∧ HasTotal rule T :=
  ⟨_, table_of (ledger aggregate tour)⟩

#print axioms supply
end CollatzLocal.Narrow.DensityRoute.Port.Profile.SeedRise
end
