module

public import Level.Count.Forecast.ForecastPowerGrid
public import Level.Count.Forecast.ForecastApply
public import Level.Count.Forecast.ForecastRenew

/-!
# Transport from a qualifying fine score with the power estimate from 67

The only time-window comparisons left as inputs are the original first
thirty and the unmarked bands at generations 30 through 66.
-/

@[expose] public section
namespace CollatzLocal.Narrow

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

attribute [local irreducible] upperFine restrictNative fine

variable {A : Finset BWord} {α : BWord → ℝ} {t j : ℕ}

namespace ForecastPower

theorem total_step (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t) (hj : j < 256)
    (hp : Price j) :
    |total A α t (j + 1) - total A α t j| ≤ coeff j * √(B A α t j) + fixed j := by
  obtain ⟨E, b, he, hc, hr⟩ := hp
  rw [total_diff]
  have hd := deletion_loss hA hα ht hj
  refine error_step (cur_le_next hj) (fun S _ x =>
    ⟨hist_nonneg hα hj.le t (nextQ j) S x, hist_cap hA hα ht hj le_rfl S x⟩)
    he (B_hist hA α t hj.le (nextQ j)) (M_hist hA α t hj) ?_ hc
    ((add_le_add_right hd _).trans hr)
  rw [sub_sub_cancel]

theorem initiate (hp : ∀ j < 30, ErrorPrice j)
    (hb : ∀ j, 30 ≤ j → j < 67 → BandPrice j) (hu : Primitive) :
    ForecastInitiation := by
  intro A α t hA hα hm ht
  have h : Input (total A α t) (B A α t) :=
    ⟨fun _ hj => delay_total hA hα hm t hj, fun i hi =>
      total_step hA hα ht (by omega) (all_prices hp hb hu i hi)⟩
  exact ⟨h.delay, h.start, h.cap⟩

end ForecastPower

theorem forecast_apply_67 (hp : ∀ j < 30, ErrorPrice j)
    (hb : ∀ j, 30 ≤ j → j < 67 → ForecastPower.BandPrice j) (hu : ForecastPower.Primitive)
    (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t)) :
    Mid.Terminal A α t ∧ LateInput t (family A 246) :=
  forecast_apply_of_init (ForecastPower.initiate hp hb hu) hA hα ht ha hs

theorem forecast_apply_transfer (hprof : MixedProfile) (hv : ForecastRenew.Transfer)
    (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t)) :
    Mid.Terminal A α t ∧ LateInput t (family A 246) :=
  forecast_apply_67 (ForecastRenew.price_early hv) (ForecastRenew.price_middle hv)
    (ForecastPower.primitive_of_mixed hprof) hA hα ht ha hs

end CollatzLocal.Narrow
end
