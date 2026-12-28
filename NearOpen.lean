module

public import NearFlow
import all ResetInitial
import all Level.Five.GateNarrowForecastClockLaw
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A monotone lower clock followed by an upper truncation

The 101st forecast is concentrated between 262489 and 303213.
An additional downward tolerance of 1911 covers the one-sided
deviation up to generation 129. The upper boundary is imposed
only at the end of this comparison.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock.Near

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active
open Half (State)
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
attribute [local irreducible] family central total

variable {j K t S : ℕ} {A : Finset BWord} {α : BWord → ℝ}

def short : Design := ⟨20999,24690,by decide,by decide,by decide⟩

noncomputable def lower (K S : ℕ) : ℝ := if 2*K ≤ S+21000 then 1 else 0
noncomputable def trimmed (K S : ℕ) : ℝ :=
  if 2*K ≤ S+21000 ∧ S ≤ 2*K+58000 then 1 else 0

theorem lower_test (K : ℕ) : ForecastTest (lower K) := by
  intro n
  unfold lower
  split <;> norm_num

theorem lower_mono (K : ℕ) : Monotone (lower K) := by
  intro x y h
  unfold lower
  split_ifs <;> first | omega | norm_num

theorem trim_test (K : ℕ) : ForecastTest (trimmed K) := by
  intro n
  unfold trimmed
  split <;> norm_num

private theorem low_exp {x : ℝ} (hx : x ≤ -2.75) : Real.exp x ≤ 0.079 := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _),
    show (2.75 : ℝ) = 1 + 1 + 0.75 by norm_num, Real.exp_add, Real.exp_add]
  have h₀ : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h₁ : (1.75 : ℝ) ≤ Real.exp 0.75 := by linarith only [Real.add_one_le_exp 0.75]
  exact (by norm_num : (1:ℝ) ≤ 0.079 * (2.7 * 2.7 * 1.75)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h₀ h₀ (by norm_num) (by positivity))
      h₁ (by norm_num) (by positivity)) (by norm_num))

private theorem late_tail (n : ℕ) (hn : n ≤ 324740) :
    1 - waitAvg n (finishBy (2*n+10000)) 0 ≤ 1 / 10^10 := by
  have hu : (n : ℝ) ≤ 324740 := by exact_mod_cast hn
  refine (waitAvg_too_late (x := 5000) (by omega) (by norm_num)
    (by push_cast; linarith)).trans ((exp_le_pow 26 ?_).trans (by norm_num))
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [hu]

private theorem gain (hl : 388371 ≤ K) (hu : K ≤ 465529) (S : ℕ) :
    0.92 * Smooth.center S ≤ waitAvg (K-140789) (lower K) S := by
  rw [Smooth.center]
  split
  · rename_i ht
    let n := K-140789
    have hn : 247582 ≤ n := by unfold n; omega
    have hN : n ≤ 324740 := by unfold n; omega
    have he : 140789+n = K := Nat.add_sub_of_le (by omega)
    have hi := waitAvg_interval (t := S) (L := 2*n-1911) (R := 2*n+10000)
      (lower_test K) n (fun i h₁ _ => by rw [lower,ite_eq_left (by omega)])
    have hp : 1 ≤ 2*n-1911 := by omega
    have hu' : (n:ℝ) ≤ 324740 := by exact_mod_cast hN
    have ha := (waitAvg_too_early (n := n) (L := 2*n-1911) (x := 955) hp (by norm_num)
      (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)).trans
      (low_exp (by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hp), Nat.cast_sub (by omega)]
        push_cast
        linarith only [hu']))
    change 0.92 * 1 ≤ waitAvg n (lower K) S
    linarith only [ha,hi,late_tail n hN]
  rw [mul_zero]
  exact ((lower_test K).avg _ _).1

private theorem data (hl : 125 ≤ j) (hu : j ≤ 129) :
    388371 ≤ d (j+3) ∧ d (j+3) ≤ 465529 ∧ curQ j ≤ 324740 ∧
      hi j ≤ 48000 ∧ lo j + hi j + 1 ≤ 100000 := by
  interval_cases j <;> decide +kernel

private theorem gap (hl : 125 ≤ j) (hu : j ≤ 129) (hs : S ∈ window j) :
    waitAvg (curQ j) (lower (d (j+3))) S - waitAvg (curQ j) (trimmed (d (j+3))) S ≤
      1 / 10^10 := by
  let n := curQ j
  have ht := (data hl hu).2.2
  rw [mem_window] at hs
  have he : d j + n = d (j+3) := Nat.add_sub_of_le (d_le (by omega) (by omega))
  have hf := lower_test (d (j+3))
  have hg := trim_test (d (j+3))
  have hh := finishBy_test (2*n+10000)
  have h (i : ℕ) : lower (d (j+3)) (S+i) - trimmed (d (j+3)) (S+i) ≤
      1 - finishBy (2*n+10000) (0+i) := by
    unfold lower trimmed finishBy
    split_ifs <;> first | omega | norm_num
  refine le_trans ?_ (late_tail n ht.1)
  have hs' := Marked.geometric_total n
  change waitAvg n _ _ - waitAvg n _ _ ≤ _
  rw [waitAvg,waitAvg,waitAvg,← hs'.tsum_eq,
    ← (hf.summable n S).tsum_sub (hg.summable n S), ← hs'.summable.tsum_sub (hh.summable n 0)]
  refine ((hf.summable n S).sub (hg.summable n S)).tsum_le_tsum (fun w => ?_)
    (hs'.summable.sub (hh.summable n 0))
  simpa only [mul_sub,mul_one] using mul_le_mul_of_nonneg_left (h w.val.valSum)
    (by positivity : 0 ≤ ((2:ℝ)^w.val.valSum)⁻¹)

private theorem trim_row (h : State A α t) (hl : 125 ≤ j) (hu : j ≤ 129)
    (hs : S ∈ window j) :
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x *
      suffixLaw (curQ j) S (lower (d (j+3))) x) -
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x *
      suffixLaw (curQ j) S (trimmed (d (j+3))) x) ≤ 1 / 10^10 := by
  have hj : j < 256 := by omega
  have hn : ∀ x, hist A α t j (curQ j) S x ≤ 1 := fun x =>
    (hist_cap h.laws.seed h.laws.weighted h.laws.positive hj
      (cur_le_next hj) S x).trans (by norm_num)
  have hd := gap hl hu hs
  rw [← suffixLaw_avg (lower_test _), ← suffixLaw_avg (trim_test _), ← residueAvg_sub] at hd
  rw [← residueAvg_sub]
  refine le_trans (residueAvg_mono fun x => ?_) hd
  rw [← mul_sub]
  refine mul_le_of_le_one_left (sub_nonneg.mpr ?_) (hn x)
  have hc := suffixLaw_scaled (a := 1) (trim_test (d (j+3))) (lower_test (d (j+3)))
    (fun i => by unfold trimmed lower; split_ifs <;> first | omega | norm_num)
    (curQ j) S x
  rwa [one_mul] at hc

private theorem trim_loss (h : State A α t) (hl : 125 ≤ j) (hu : j ≤ 129) :
    Active.clock A α t j (lower (d (j+3))) ≤
      Active.clock A α t j (trimmed (d (j+3))) + 0.00001 := by
  have hc : ((window j).card : ℝ) ≤ 100000 := by
    rw [card_window (by omega)]
    exact_mod_cast (data hl hu).2.2.2.2
  have hd := sum_le_sum (fun S hS => trim_row h hl hu (S := S) hS)
  rw [sum_sub_distrib,← mark_hist h.laws.seed α t (by omega : j ≤ 256)
    (lower (d (j+3))),← mark_hist h.laws.seed α t (by omega : j ≤ 256)
    (trimmed (d (j+3))),sum_const,nsmul_eq_mul] at hd
  unfold Active.clock
  linarith only [hd,hc]

theorem start (h : State A α t) (hl : 125 ≤ j) (hu : j ≤ 129) :
    0.449 * total A α t 144 - 0.000011 ≤ Active.clock A α t j (trimmed (d (j+3))) := by
  have hs := transport h (by omega : 101 ≤ j) hu (lower_test (d (j+3))) (lower_mono _)
  have hd := data hl hu
  have hz := clock_scaled h.laws.weighted (by decide : 101 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) (by norm_num : (0.92 : ℝ) ≤ 1)
    Smooth.test ((lower_test (d (j+3))).avg _) (gain hd.1 hd.2.1)
  have hcard : (window 101).card = 37725 := by
    rw [card_window (by decide), Smooth.initial_dates.2.2.1, Smooth.initial_dates.2.2.2.1]
  have hh := Smooth.center_at h.laws (by decide : 30 ≤ 101) (by decide) hcard
    (fun _ hx => Smooth.center_loss hx)
  have hm := (Smooth.scale_bounds checked_profile h.laws h.score).2.1
  linarith only [hs,hz,hh,hm,trim_loss h hl hu]

#print axioms gain
#print axioms start

end CollatzLocal.Narrow.Fourth.JointClock.Near
end
