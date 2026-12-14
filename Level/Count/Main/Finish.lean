module

public import Level.Count.Main.Short
public import Level.Count.Selection.Offers
public import Level.Count.Selection.SelectRates
public import Level.Count.Power.PowerBound
public import Level.Count.Forecast.ForecastCertified
public import Level.Count.Lift.LiftOptimizedSolved
public import Level.Count.Arc.ArcDiscount

/-!
# The lower count at the original two deadlines

We select residue classes using one time arc. Each selected class gives
both visit estimates. The arithmetic construction then routes distinct
leaves through those classes without asking for independent visits.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset LiftReplay

set_option exponentiation.threshold 2500
set_option maxRecDepth 6144

theorem offers_of_mixed (hp : MixedProfile) : ForecastGoal Offers := by
  apply offer_of_forecast
  intro A α t hA hα ht ha hs
  exact forecast_apply_mixed hp hA hα ht ha hs

/-- Common application of the three Fourier bounds. -/
theorem count_from_transforms (ht : NewTree.PrincipalTable)
    (hp : MixedProfile) (hc : ArcCover) (hd : DelayRows 525)
    (N : ℕ) : ⌊(1 / 2 ^ (415241 : ℕ) : ℚ) * N⌋₊ ≤ (Five.clockBand N).card := by
  obtain ⟨G,F,hg,hG,loss,good⟩ :=
    select600_of_profiles hp.primitive hc hd (offers_of_mixed hp)
  exact short_count ht (Optimized.mixed398 hg hG loss) (fun y hy => (good y hy).2) N

/-- A finite sufficient condition for the count at every size. -/
theorem count_from_checks (ht : NewTree.PrincipalTable)
    (hp : PowerTile.Early) (h₀ : ArcInteger.LowCover 3) (h₁ : ArcInteger.HighCover)
    (h₂ : PacketDiscount.Difficult 525)
    (N : ℕ) : ⌊(1 / 2 ^ (415241 : ℕ) : ℚ) * N⌋₊ ≤ (Five.clockBand N).card :=
  count_from_transforms ht hp.mixed (ArcInteger.finite_cover h₀ h₁)
    (PacketDiscount.Difficult.rows le_rfl h₂) N

end CollatzLocal.Narrow
end
