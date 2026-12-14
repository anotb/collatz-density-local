module

public import Level.Count.Forecast.ForecastClockStart
public import Level.Count.Comparison.ActiveClock

/-!
# The finite clock comparison on active geometric families

All booked mass is included at each generation. At the terminal generation
the horizon can be shortened without imposing any further window.
-/

@[expose] public section
namespace CollatzLocal.Narrow

set_option maxRecDepth 8192

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active ForecastSetup

noncomputable def clockDeletion (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) : ℝ :=
  (∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
    hist A α t j (nextQ j) S x * refDensity (nextQ j) x)) -
      (M A α t (j + 1) + drops A α t j)

structure ForecastLaws (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) : Prop where
  seed : Seed A
  weighted : Weighted A α
  decreasing : Decreasing A α
  positive : 1 ≤ t
  early : ForecastSetup (total A α t) (B A α t)
  band : ClockBandEstimate
  debit : ∀ j, 144 ≤ j → j < 253 → |clockDeletion A α t j| ≤ forecastF j

variable {A : Finset BWord} {α : BWord → ℝ} {t j K q : ℕ} {F : ℕ → ℝ}

namespace ForecastLaws

private theorem center_row (h : ForecastLaws A α t) (hu : j < 256) (S : ℕ)
    (hS : 1 - waitAvg (curQ j) clockCenter S ≤ 1 / 1000000000) :
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x * refDensity (curQ j) x) -
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x *
      suffixLaw (curQ j) S clockCenter x) ≤ 1 / 1000000000 := by
  have hn : ∀ x, hist A α t j (curQ j) S x ≤ 1 := fun x =>
    (hist_cap h.seed h.weighted h.positive hu (cur_le_next hu) S x).trans
      (by norm_num)
  rw [← residueAvg_sub]
  refine le_trans ?_ ((suffixLaw_gap clockCenter_test (curQ j) S).trans_le
    hS)
  refine residueAvg_mono fun x => ?_
  rw [← mul_sub]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (suffixLaw_le_ref clockCenter_test _ _ _)) (hn x)

private theorem center_at (h : ForecastLaws A α t) (hl : 30 ≤ j) (hu : j < 256)
    (hcard : (window j).card = 126868)
    (hclock : ∀ S ∈ window j, 1 - waitAvg (curQ j) clockCenter S ≤ 1 / 1000000000) :
    total A α t j ≤ clock A α t j clockCenter + 0.001 := by
  have he : M A α t j = ∑ S ∈ window j, residueAvg (curQ j) (fun x =>
      hist A α t j (curQ j) S x * refDensity (curQ j) x) := by
    rw [hist_pair_sum h.seed α t hu.le (curQ j)
      (fun _ => refDensity (curQ j))]
    simp only [M, look_zero hl, value_zero, continuation, mul_assoc]
  have hd := sum_le_sum (fun S hS => h.center_row hu S (hclock S hS))
  rw [sum_sub_distrib, ← he, ← mark_hist h.seed α t hu.le clockCenter,
    sum_const, nsmul_eq_mul] at hd
  rw [hcard] at hd
  unfold total clock
  linarith only [hd]

theorem center (h : ForecastLaws A α t) :
    total A α t 144 ≤ clock A α t 144 clockCenter + 0.001 := by
  have hcard : (window 144).card = 126868 := by
    rw [card_window (by decide), end_dates.2.2.1, end_dates.2.2.2.1]
  exact h.center_at (by decide : 30 ≤ 144) (by decide) hcard (fun _ hS => clockCenter_loss hS)

private theorem pairing (h : ForecastLaws A α t) (hl : 144 ≤ j) (hu : j < 253)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (hf : ForecastTest F)
    {δ : ℝ} (hδ : |δ| ≤ forecastF j) :
    |(∑ S ∈ window j, residueAvg q (fun x => hist A α t j q S x * suffixLaw q S F x)) - δ -
      (∑ S ∈ window j, residueAvg q (fun x =>
        hist A α t j q S x * proj (curQ j) (suffixLaw q S F) x))| ≤
      clockLoss j (B A α t j) := by
  refine clock_compare_abs h.band hl hu hq hqt (fun S _ x => ?_)
    (B_hist h.seed α t (by omega : j ≤ 256) q) hf hδ
  exact ⟨hist_nonneg h.weighted (by omega) _ _ _ _,
    hist_cap h.seed h.weighted h.positive (by omega) hqt S x⟩

/-- The same conductor estimate controls the constant mark. -/
theorem scalar (h : ForecastLaws A α t) :
    ClockScalar (total A α t) (B A α t) := by
  refine ⟨h.early.delay, fun i hl hu => ?_⟩
  have hi : i < 256 := by omega
  have hp := h.pairing hl hu (cur_le_next hi) le_rfl (F := fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (h.debit i hl hu)
  have h₀ := M_hist h.seed α t hi
  rw [look_zero (by omega : 30 ≤ i)] at h₀
  simp only [law_zero] at h₀
  simp only [suffixLaw_one, clockDeletion] at hp
  rw [total_diff]
  linarith only [h₀, (abs_le.mp hp).2]

theorem start (h : ForecastLaws A α t)
    (hs : 5.02 ≤ total A α t 0 - forecastPenalty (B A α t)) :
    ClockStart (total A α t) (total A α t 144 + extra (total A α t)) :=
  h.early.normalized hs fun i hi => B_nonneg h.weighted t (by omega)

theorem floor (h : ForecastLaws A α t)
    (hs : 5.02 ≤ total A α t 0 - forecastPenalty (B A α t)) :
    0.031 ≤ total A α t 144 :=
  (h.early.start hs fun i hi => B_nonneg h.weighted t (by omega)).1

private theorem full (h : ForecastLaws A α t)
    (hl : 144 ≤ j) (hu : j < 253) (hf : ForecastTest F) :
    clock A α t j (waitAvg (d (j + 4) - d (j + 3)) F) ≤
      clock A α t (j + 1) F + clockLoss j (B A α t j) := by
  have hj : j < 256 := by omega
  have hp := h.pairing hl hu (cur_le_next hj) le_rfl hf (h.debit j hl hu)
  have hn := clock_next_le h.seed h.weighted h.decreasing t (by omega : 30 ≤ j) hj hf
  have ht := clock_proj h.seed α t hj.le (cur_le_next hj) hf
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j + 4) - d (j + 3) by unfold nextQ curQ; omega] at ht
  unfold clockDeletion at hp
  linarith only [ht, hn, (abs_le.mp hp).1]

theorem controls (h : ForecastLaws A α t)
    (hs : 5.02 ≤ total A α t 0 - forecastPenalty (B A α t)) :
    ClockControl (total A α t) (credited (total A α t) (clock A α t)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [credited_start]
    exact h.center
  · intro F G hF hG hf
    rw [credited_start, credited_start]
    exact clock_scaled h.weighted (by decide) (booked_nonneg h.decreasing t (by decide))
      (by norm_num) hF hG hf
  · intro i hl hu F hf
    have ha := (h.full hl hu hf).trans (add_le_add le_rfl (h.scalar.cost (h.start hs) hl hu))
    unfold credited forecastClockCost
    unfold forecastClockCost at ha
    linarith only [ha]

end ForecastLaws

theorem forecast_terminal (h : ForecastLaws A α t)
    (hs : 5.02 ≤ total A α t 0 - forecastPenalty (B A α t))
    (hl : 144 ≤ j) (hu : j < 253) (hk : d (j + 3) ≤ K) (hK : K ≤ d (j + 4)) :
    0.006 ≤ booked A α t j + ∑ u ∈ family A j,
      Active.scale * α u * rawTerm t u * suffixLaw (K - d j) u.length (clockWindow K)
        ((bsrc u t).num : ResidueGroup (K - d j)) := by
  have hj : j ≤ 256 := by omega
  have hq : curQ j ≤ K - d j := Nat.sub_le_sub_right hk _
  have hqt : K - d j ≤ nextQ j := Nat.sub_le_sub_right hK _
  have hp := h.pairing hl hu hq hqt (clockWindow_test K) (δ := 0)
    (by simpa using forecastF_nonneg j)
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have ht := clock_proj h.seed α t hj hq (clockWindow_test K)
  rw [show K - d j - curQ j = K - d (j + 3) by unfold curQ; omega] at ht
  rw [hist_pair_sum h.seed α t hj (K - d j) (fun S => suffixLaw (K - d j) S (clockWindow K))]
    at hp
  refine ForecastSetup.partial_lower (h.controls hs) (h.floor hs) hl hu hk hK ?_
  linarith only [ht, (abs_le.mp hp).1, h.scalar.cost (h.start hs) hl hu]

end CollatzLocal.Narrow
end
