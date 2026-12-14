module

public import Level.Count.Forecast.ForecastTerminal
public import Level.Count.Comparison.ActivePair
public import Level.Count.Comparison.ErrorTotal
public import Level.Count.Comparison.ErrorLate
public import Level.Count.Comparison.ErrorClock
public import Level.Count.Comparison.MidInput

/-!
# From the fine score to the intermediate and late families

The first 144 comparisons use only their unmarked prices. Every later
comparison uses the same clock estimates, including the constant test.
For intermediate heights the continuation weights may decrease. At the
late reset the entrance weights are inherited along the selected paths.
-/

@[expose] public section
namespace CollatzLocal.Narrow

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

attribute [local irreducible] upperFine restrictNative fine

variable {A : Finset BWord} {α β : BWord → ℝ} {t : ℕ}

def ForecastInitiation : Prop :=
  ∀ {A : Finset BWord} {α : BWord → ℝ} {t : ℕ},
    Seed A → Weighted A α → Decreasing A α → 1 ≤ t →
      ForecastSetup (total A α t) (B A α t)

theorem forecast_laws (hp : ForecastInitiation) (hA : Seed A)
    (hα : Weighted A α) (hm : Decreasing A α) (ht : 1 ≤ t) :
    ForecastLaws A α t := by
  refine ⟨hA, hα, hm, ht, hp hA hα hm ht, ?_, ?_⟩
  · intro l u q r W hl hu hr hw hh hd S F hF
    exact error_clock hl hu hr hw hh hd S hF
  · intro j hl hu
    have h := (deletion_loss hA hα ht (by omega : j < 256)).trans (endpointCost_le hl (by omega))
    simpa only [look_zero (by omega : 30 ≤ j), law_zero, clockDeletion] using h

private theorem entry_of_weights (hA : Seed A) (hβ : Weighted A β) (hm : Decreasing A β)
    (he : ∀ u ∈ A, β u = α u) (ht : 1 ≤ t) (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t)) :
    5.02 ≤ total A β t 0 - forecastPenalty (B A β t) := by
  have hscore := congrArg (fun F : ResidueGroup 2400 → ℝ =>
    nativeScore (restrictNative F) (upperFine t)) (fine_congr he)
  exact entrance hA hβ hm ht ha (hs.trans_eq hscore.symm) entrance_debit

theorem forecast_mid (hp : ForecastInitiation) (hA : Seed A) (ht : 1 ≤ t)
    (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t)) :
    Mid.Terminal A α t := by
  intro β hβ hm he j K hl hu hk hK
  have h := forecast_laws hp hA hβ hm ht
  exact (by norm_num : (0.0035 : ℝ) ≤ 0.006).trans
    (forecast_terminal h (entry_of_weights hA hβ hm he ht ha hs) hl hu hk hK)

theorem forecast_reset_upper (hp : ForecastInitiation)
    (hA : Seed A) (ht : 1 ≤ t) (j : ℕ) (hl : 243 ≤ j) (hu : j ≤ 246) :
    total A (fun _ => 1) t j ≤ 100 := by
  have hw := one_weighted A
  have hm := inherited_decreasing (one_inherited A)
  have h := forecast_laws hp hA hw hm ht
  have hs := h.early.cap (total_cap hA hw ht) (fun _ hi => raw_cap hA hw hm ht hi)
  have hb := (h.scalar.later hs (by omega : 144 ≤ j) (by omega)).1
  linarith only [hb, ClockGrid.spent_le (by omega : 144 ≤ j) (by omega)]

theorem forecast_late (hp : ForecastInitiation) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t)) :
    LateInput t (family A 246) := by
  have hw := extendWeight_weighted hA hα
  have hi := extendWeight_inherited hA α
  have hm := inherited_decreasing hi
  have h := forecast_laws hp hA hw hm ht
  have he : ∀ u ∈ A, extendWeight A α u = α u :=
    fun u hu => extendWeight_eq hA α hu (List.prefix_refl _)
  have h₀ := entry_of_weights hA hw hm he ht ha hs
  exact late_input hA hw hi (forecast_reset_upper hp hA ht)
    ((by norm_num : (0.004 : ℝ) ≤ 0.006).trans (ForecastSetup.restart (h.controls h₀) (h.floor h₀)))

theorem forecast_apply_of_init (hp : ForecastInitiation) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t)) :
    Mid.Terminal A α t ∧ LateInput t (family A 246) :=
  ⟨forecast_mid hp hA ht ha hs, forecast_late hp hA hα ht ha hs⟩

theorem forecast_init (hp : ∀ j < 144, ErrorPrice j) : ForecastInitiation := by
  intro A α t hA hα hm ht
  exact (early hA hα hm t fun j hj => error_total hA hα ht (by omega) (hp j hj)).setup

theorem forecast_apply (hp : ∀ j < 144, ErrorPrice j) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t)) :
    Mid.Terminal A α t ∧ LateInput t (family A 246) :=
  forecast_apply_of_init (forecast_init hp) hA hα ht ha hs

end CollatzLocal.Narrow
end
