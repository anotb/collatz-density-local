module

public import Level.Count.Forecast.ForecastClockGrid
public import Level.Count.Forecast.ForecastClockLaw

/-!
# Propagation of the clock lower bound to any intermediate count

The marked functional includes all previously booked masses. On the first
stage its positivity transports the central interval estimate. Later stages
are tested with successive backward convolutions of the terminal interval.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Active ClockGrid

/-- Local conditions for the clock law. Booked mass contributes at every
test value, including when a test vanishes identically. -/
structure ClockControl (M : ℕ → ℝ) (L : ℕ → (ℕ → ℝ) → ℝ) : Prop where
  start : M 144 ≤ L 144 clockCenter + 0.001
  mono : ∀ F G, ForecastTest F → ForecastTest G →
    (∀ t, 0.49 * F t ≤ G t) → 0.49 * L 144 F ≤ L 144 G
  step : ∀ j, 144 ≤ j → j < 253 → ∀ F, ForecastTest F →
    L j (waitAvg (d (j + 4) - d (j + 3)) F) ≤ L (j + 1) F + forecastClockCost j * M 144

namespace ClockControl

variable {M : ℕ → ℝ} {L : ℕ → (ℕ → ℝ) → ℝ} {j K : ℕ}

theorem price (h : ClockControl M L) (hl : 144 ≤ j) (hu : j ≤ 253)
    (hk : d (j + 3) ≤ K) (hK : K ≤ 400000000) :
    0.49 * (M 144 - 0.001) ≤
      L j (waitAvg (K - d (j + 3)) (clockWindow K)) + spent j * M 144 := by
  induction j, hl using Nat.le_induction with
  | base =>
    have he : d (144 + 3) = 943393 := end_dates.2.1
    rw [he] at hk ⊢
    have ha := h.mono _ _ clockCenter_test ((clockWindow_test K).avg (K - 943393))
      (clockWindow_gain hk hK)
    have hz : spent 144 = 0 := by rw [spent, ClockGrid.start]; norm_num
    rw [hz]
    linarith only [ha, h.start]
  | succ j hj ih =>
    have ht := (grid (j := j) (by omega)).later
    have he : d (j + 1 + 3) = d (j + 4) := rfl
    rw [he] at hk ⊢
    have hp := ih (by omega) (ht.le.trans hk)
    rw [show K - d (j + 3) = d (j + 4) - d (j + 3) + (K - d (j + 4)) by omega,
      waitAvg_add (clockWindow_test K)] at hp
    have hs := h.step j hj (by omega) _ ((clockWindow_test K).avg (K - d (j + 4)))
    unfold forecastClockCost at hs
    linarith only [hp, hs]

private theorem net {m c r : ℝ} (hm : 0.046 ≤ m) (hc : c ≤ 0.17)
    (hr : 0.49 * (m - 0.001) ≤ r + c * m) : 0.014 ≤ r := by
  have hu := mul_le_mul_of_nonneg_right hc (by linarith only [hm] : 0 ≤ m)
  linarith only [hm, hu, hr]

theorem complete (h : ClockControl M L) (hs : 0.046 ≤ M 144)
    (hl : 144 ≤ j) (hu : j ≤ 253) :
    0.014 ≤ L j (clockWindow (d (j + 3))) := by
  have hmax : d 256 ≤ 400000000 := by decide +kernel
  have hk := (d_le (i := j + 3) (by omega) (by decide : 256 ≤ 259)).trans hmax
  have hp := h.price hl hu le_rfl hk
  rw [Nat.sub_self, waitAvg_zero] at hp
  exact net hs (spent_le hl hu) hp

theorem partial_lower (h : ClockControl M L) (hs : 0.046 ≤ M 144)
    (hl : 144 ≤ j) (hu : j < 253) (hk : d (j + 3) ≤ K) (hK : K ≤ d (j + 4))
    {C : ℝ} (hc : L j (waitAvg (K - d (j + 3)) (clockWindow K)) ≤
      C + forecastClockCost j * M 144) : 0.014 ≤ C := by
  have hmax : d 256 ≤ 400000000 := by decide +kernel
  have hk' := hK.trans ((d_le (i := j + 4) (by omega) (by decide : 256 ≤ 259)).trans hmax)
  have hp := h.price hl hu.le hk hk'
  unfold forecastClockCost at hc
  exact net hs (spent_le (j := j + 1) (by omega) hu)
    (by linarith only [hp, hc])

theorem restart (h : ClockControl M L) (hs : 0.046 ≤ M 144) :
    0.014 ≤ L 246 (clockWindow 249848476) := by
  have hp := h.complete hs (by decide : 144 ≤ 246) (by decide)
  have he : d (246 + 3) = 249848476 := by decide +kernel
  rwa [he] at hp

end ClockControl
end CollatzLocal.Narrow
end
