module

public import Level.Count.Forecast.ForecastWait
public import Level.Count.Forecast.ForecastClockDefs
public import Level.Count.Comparison.ActiveDefs
public import Level.Count.Comparison.LateSeed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A one-sided test for the terminal clock

A direct bounded mark permits a longer interval on the upper side.
Consequently a single median inequality is enough. The independent
increment is tested on [2n, 2n + 99000] at every terminal count.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five

theorem clockCenter_test : ForecastTest clockCenter := by
  intro t
  unfold clockCenter
  split <;> norm_num

theorem clockWindow_test (K : ℕ) : ForecastTest (clockWindow K) := by
  intro t
  unfold clockWindow
  split <;> norm_num

variable {F : ℕ → ℝ} {n t L R : ℕ}

theorem waitAvg_interval (hF : ForecastTest F) (n : ℕ)
    (h : ∀ i : ℕ, L < i → i ≤ R → F (t + i) = 1) :
    waitAvg n (finishBy R) 0 - waitAvg n (finishBy L) 0 ≤ waitAvg n F t := by
  have hr := (finishBy_test R).summable n 0
  have hl := (finishBy_test L).summable n 0
  rw [waitAvg, waitAvg, ← hr.tsum_sub hl]
  refine (hr.sub hl).tsum_le_tsum (fun w => ?_) (hF.summable n t)
  simp only [Pi.sub_apply, ← mul_sub, Nat.zero_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold finishBy
  split_ifs with hu hd hd
  · simpa using (hF (t + w.1.valSum)).1
  · rw [h _ (lt_of_not_ge hd) hu, sub_zero]
  · linarith only [(hF (t + w.1.valSum)).1]
  · simpa using (hF (t + w.1.valSum)).1

theorem waitAvg_complement (n L : ℕ) :
    1 - waitAvg n (finishBy L) 0 = bmass ((allWords L).filter (fun w => ones w < n)) := by
  rw [waitAvg_finishBy, ← mass_complement (filter_subset _ _)]
  congr 1
  ext w
  simp only [mem_sdiff, mem_filter]
  exact ⟨fun h => ⟨h.1, lt_of_not_ge (fun h' => h.2 ⟨h.1, h'⟩)⟩,
    fun h => ⟨h.1, fun h' => h.2.not_ge h'.2⟩⟩

theorem waitAvg_too_late (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x)
    (hd : (n : ℝ) + x ≤ (L : ℝ) / 2) :
    1 - waitAvg n (finishBy L) 0 ≤ Real.exp (-2 * x ^ 2 / L) := by
  rw [waitAvg_complement, ← fair_take_mass (le_refl L) (fun w => ones w < n)]
  exact take_ones_lt_le hL le_rfl hx hd

theorem waitAvg_too_early (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x)
    (hd : (L : ℝ) / 2 + x < n) :
    waitAvg n (finishBy L) 0 ≤ Real.exp (-2 * x ^ 2 / L) := by
  rw [waitAvg_finishBy, ← fair_take_mass (le_refl L) (fun w => n ≤ ones w)]
  exact take_ones_ge_le hL le_rfl hx hd

private theorem exp_le_pow {x : ℝ} (a : ℕ) (h : x ≤ -(a : ℝ)) :
    Real.exp x ≤ 1 / (2.5 : ℝ) ^ a := by
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_neg, ← one_div, ← mul_one (a : ℝ), Real.exp_nat_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _)

/-- Radius 4500 at the 144th forecast. The trit histogram bound is applied
after this fair estimate, separately for each allowed parent clock. -/
theorem clockCenter_loss (ht : t ∈ Active.window 144) :
    1 - waitAvg (Active.curQ 144) clockCenter t ≤ 1 / 1000000000 := by
  have he : Active.curQ 144 = 124641 := by decide +kernel
  rw [he]
  rw [Active.mem_window, Active.end_dates.1, Active.end_dates.2.2.1,
    Active.end_dates.2.2.2.1] at ht
  have hi := waitAvg_interval (t := t) (L := 244781) (R := 253782)
    clockCenter_test 124641 (fun i hl hr => by rw [clockCenter, ite_eq_left (by omega)])
  have hl := (waitAvg_too_early (n := 124641) (L := 244781) (x := 2250)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 32 (by norm_num))
  have hr := (waitAvg_too_late (n := 124641) (L := 253782) (x := 2250)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 32 (by norm_num))
  linarith only [hi, hl, hr]

private theorem upper_wait (n : ℕ) (hn : n ≤ 400000000) :
    1 - waitAvg n (finishBy (2 * n + 99000)) 0 ≤ 0.01 := by
  have hu : (n : ℝ) ≤ 400000000 := by exact_mod_cast hn
  refine (waitAvg_too_late (x := 49500) (by omega) (by norm_num) ?_).trans ?_
  · push_cast
    linarith
  refine (exp_le_pow 6 ?_).trans (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [hu]

theorem clockWindow_gain {K : ℕ} (hl : 943393 ≤ K) (hu : K ≤ 400000000) (t : ℕ) :
    0.49 * clockCenter t ≤ waitAvg (K - 943393) (clockWindow K) t := by
  rw [clockCenter]
  split
  · rename_i ht
    rcases hl.eq_or_lt with rfl | hk
    · rw [Nat.sub_self, waitAvg_zero, clockWindow, ite_eq_left (by omega)]
      norm_num
    let n := K - 943393
    have hn : 0 < n := by unfold n; omega
    have hm := seed_half (h := n) (S := 2 * n - 1) (by omega)
    rw [← waitAvg_complement] at hm
    have hi := waitAvg_interval (t := t) (L := 2 * n - 1) (R := 2 * n + 99000)
      (clockWindow_test K) n (fun i hi hu => by
        rw [clockWindow, ite_eq_left (by unfold n at *; omega)])
    have hr := upper_wait n (by unfold n; omega)
    change 0.49 * 1 ≤ waitAvg n (clockWindow K) t
    linarith only [hm, hi, hr]
  · rw [mul_zero]
    exact ((clockWindow_test K).avg _ _).1

end CollatzLocal.Narrow
end
