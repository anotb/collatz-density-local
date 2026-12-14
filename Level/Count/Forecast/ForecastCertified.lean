module

public import Level.Count.Forecast.ForecastPowerApply
public import Level.Count.Comparison.ErrorRenew
public import Level.Count.Power.PowerMain

/-! # Conditional propagation from the pointwise Fourier estimate -/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192

attribute [local irreducible] upperFine restrictNative fine

variable {A : Finset BWord} {α : BWord → ℝ} {t : ℕ}

theorem forecast_apply_mixed (hprof : MixedProfile)
    (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t)) :
    Mid.Terminal A α t ∧ LateInput t (family A 246) :=
  forecast_apply_transfer hprof (by
    intro c j e b hc hj hp S
    exact Renew.priced_law hprof ForecastRenew.ledger hc hj hp S) hA hα ht ha hs

theorem forecast_apply_finite (hprof : FiniteProfile)
    (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t)) :
    Mid.Terminal A α t ∧ LateInput t (family A 246) :=
  forecast_apply_mixed hprof.extend hA hα ht ha hs

end CollatzLocal.Narrow
end
