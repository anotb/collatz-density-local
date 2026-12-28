module

public import FourthTail
public import FourthCrossings
public import FourthOpening

/-!
# Analytic inputs for the sharp terminal clock

The middle range uses a clipped density approximation and the
first-crossing forecast. The later range can use the earlier
four-date comparison with a single shifted opening mark.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192
attribute [local irreducible] HighFine Active.fine Active.family

/-- The old unmarked profile is sufficient for the forecast initialization. -/
theorem initiation : ForecastInitiation :=
  (Relax.profile (PowerLocal.lower.short.join
    (Bridge.strideEight TwinClaim.eight PowerPath.longFamily (@PowerGuard.outer39))).early).initiate

def MiddleBookings : Prop :=
  ∀ (A : Finset BWord) (α : BWord → ℝ) (t : ℕ), Active.Seed A →
    (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) → HighFine A α t →
    ∀ N : ℕ, 2 ^ 1200 * t ≤ N → N < 2 ^ (150000000 : ℕ) * t → Bookings 80000000 N t

def ResetPrice : Prop :=
  ∀ (A : Finset BWord) (α : BWord → ℝ) (t : ℕ), Active.Seed A →
    (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) → HighFine A α t → Opening A α t

theorem terminal_of_crossings (ha : Approximation 80000000)
    (hm : MiddleBookings) (hr : ResetPrice) : Terminal 1959 120 := by
  intro z hz t ht he N hN
  have ht' : 1 ≤ t := le_trans (by decide) ht
  obtain ⟨A, α, hA, hα, hs⟩ := hz.lift_score ht' he
  rcases lt_or_ge N (2 ^ (150000000 : ℕ) * t) with hn | hn
  · exact (hm A α t hA hα hs N hN hn).visit ha ht' hN
  exact (hr A α t hA hα hs).visit initiation hA hα hs hn

#print axioms initiation
#print axioms terminal_of_crossings

end CollatzLocal.Narrow.Fourth
end
