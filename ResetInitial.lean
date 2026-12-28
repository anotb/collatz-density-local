module

public import ResetWait
public import Level.Five.GateNarrowForecastTerminal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A smoothed lower bound at generation 101

The forecast has another 16254 waits. A radius 1500 controls this
part. The remaining 249707687 independent waits have all atoms at
most 1/54000, so moving the lower boundary by 17133 loses less than
0.318 from the median. The other boundary is far above the mean.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Smooth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

noncomputable def center (t : ℕ) : ℝ := if 262489 ≤ t ∧ t ≤ 303213 then 1 else 0

theorem test : ForecastTest center := by
  intro t
  unfold center
  split <;> norm_num

private theorem tiny {x : ℝ} (hx : x ≤ -30) : Real.exp x ≤ 1 / (2 * 10 ^ 11) := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [Real.exp_neg, show (30 : ℝ) = ↑(30 : ℕ) * (1 : ℝ) by norm_num,
    Real.exp_nat_mul, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((by norm_num : (2 : ℝ) * 10 ^ 11 ≤ 2.7 ^ 30).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 30))

theorem initial_dates :
    curQ 101 = 16254 ∧ d 101 = 124535 ∧ lo 101 = 17589 ∧ hi 101 = 20135 ∧
    d 104 = 140789 ∧ d 249 = 249848476 := by decide +kernel

private theorem center_loss {t : ℕ} (ht : t ∈ window 101) :
    1 - waitAvg (curQ 101) center t ≤ 1 / 10 ^ 11 := by
  obtain ⟨he,hd,hl,hu,_⟩ := initial_dates
  rw [he]
  rw [mem_window,hd,hl,hu] at ht
  have hi := waitAvg_interval (t := t) (L := 31007) (R := 34008) test 16254
    (fun i hx hy => by rw [center, ite_eq_left (by omega)])
  have h₁ := (waitAvg_too_early (n := 16254) (L := 31007) (x := 750)
    (by decide) (by norm_num) (by norm_num)).trans (tiny (by norm_num))
  have h₂ := (waitAvg_too_late (n := 16254) (L := 34008) (x := 750)
    (by decide) (by norm_num) (by norm_num)).trans (tiny (by norm_num))
  linarith only [hi, h₁, h₂]

private theorem gain_aux {n : ℕ} (hn : n = 249707687) (t : ℕ) :
    0.182 * center t ≤ waitAvg n (clockWindow 249882688) t := by
  rw [center]
  split
  · rename_i ht
    have hm := seed_half (h := n) (S := 2*n-1) (by omega)
    rw [← waitAvg_complement] at hm
    have hi := waitAvg_interval (t := t) (L := 2*n - 1 + 17133) (R := 2*n + 200000)
      (clockWindow_test 249882688) n (fun i h₁ h₂ => by
        rw [clockWindow, ite_eq_left (by omega)])
    have hl := cdf_move (D := 27000) (k := n-1) (by omega) (by decide) (2*n-1) 17133
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hl
    have hu := (waitAvg_too_late (n := n) (L := 2*n+200000) (x := 100000)
      (by omega) (by norm_num) (by push_cast; linarith)).trans
        (tiny (by rw [div_le_iff₀ (by positivity)]; push_cast; rw [hn]; norm_num))
    push_cast at hl
    linarith only [hi, hm, hl, hu]
  rw [mul_zero]
  exact ((clockWindow_test 249882688).avg n _).1

noncomputable def target (j : ℕ) : ℕ → ℝ :=
  waitAvg (249848476 - d (j+3)) (clockWindow 249882688)

theorem target_test (j : ℕ) : ForecastTest (target j) :=
  (clockWindow_test _).avg _

theorem gain (t : ℕ) : 0.182 * center t ≤ target 101 t := by
  apply gain_aux
  rw [show 101 + 3 = (104 : ℕ) by decide, initial_dates.2.2.2.2.1]

variable {A : Finset BWord} {α : BWord → ℝ} {t j : ℕ}

private theorem center_row (h : ForecastLaws A α t) (hu : j < 256) (S : ℕ)
    (hS : 1 - waitAvg (curQ j) center S ≤ 1 / 10 ^ 11) :
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x * refDensity (curQ j) x) -
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x *
      suffixLaw (curQ j) S center x) ≤ 1 / 10 ^ 11 := by
  have hn : ∀ x, hist A α t j (curQ j) S x ≤ 1 := fun x =>
    (hist_cap h.seed h.weighted h.positive hu (cur_le_next hu) S x).trans
      (by norm_num)
  rw [← residueAvg_sub]
  refine le_trans ?_ ((suffixLaw_gap test (curQ j) S).trans_le hS)
  refine residueAvg_mono fun x => ?_
  rw [← mul_sub]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (suffixLaw_le_ref test _ _ _)) (hn x)

private theorem center_at (h : ForecastLaws A α t) (hl : 30 ≤ j) (hu : j < 256)
    (hcard : (window j).card = 37725)
    (hclock : ∀ S ∈ window j, 1 - waitAvg (curQ j) center S ≤ 1 / 10 ^ 11) :
    total A α t j ≤ clock A α t j center + 0.000001 := by
  have he : M A α t j = ∑ S ∈ window j, residueAvg (curQ j) (fun x =>
      hist A α t j (curQ j) S x * refDensity (curQ j) x) := by
    rw [hist_pair_sum h.seed α t hu.le (curQ j) (fun _ => refDensity (curQ j))]
    simp only [M, look_zero hl, value_zero, continuation, mul_assoc]
  have hd := sum_le_sum (fun S hS => center_row h hu S (hclock S hS))
  rw [sum_sub_distrib, ← he, ← mark_hist h.seed α t hu.le center, sum_const, nsmul_eq_mul] at hd
  rw [hcard] at hd
  unfold total clock
  linarith only [hd]

theorem initial (h : ForecastLaws A α t) :
    0.182 * (total A α t 101 - 0.000001) ≤ clock A α t 101 (target 101) := by
  have hcard : (window 101).card = 37725 := by
    rw [card_window (by decide), initial_dates.2.2.1, initial_dates.2.2.2.1]
  have hh := center_at h (by decide : 30 ≤ 101) (by decide) hcard (fun _ hx => center_loss hx)
  have hz := clock_scaled h.weighted (by decide : 101 ≤ 256)
    (booked_nonneg h.decreasing t (by decide)) (by norm_num : (0.182 : ℝ) ≤ 1)
    test (target_test 101) gain
  linarith only [hh, hz]

#print axioms initial
end CollatzLocal.Narrow.Fourth.Smooth
end
