module
public import D37DeltaIceAirLaunch
public import D37DeltaIceWindFund
import all D37Clock29Visit
import all D37ForwardVisit
import all D37ClockLower
import all BookingIntegration
import all ClockFinish

/-! A deficit measured at date 93 is charged against all continuations
from date 92 before taking a square root. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Air
open Wind (ratio ratio_lt ratio_pos cumulative)
open Finset CollatzPosDens.Level.FixedTime Five Fourth Restart
open CollatzPosDens hiding scale
open Active hiding Seed family Weighted Decreasing Inherited B hist M drops booked total mark clock family_prefix
    family_shape family_head family_sum family_sum_add extendWeight_eq extendWeight_weighted
    extendWeight_inherited inherited_decreasing mem_family weight_tails family_offset one_weighted
    one_inherited B_nonneg M_nonneg drops_nonneg drops_zero booked_nonneg M_le_total total_of_inherited
    descendants_le delay delay_total through_date M_next total_diff hist_nonneg hist_pair hist_pair_sum
    B_hist row_spaced hist_cap M_hist M_next_hist mark_hist booked_zero reset_upper reset_central
    late_input clock_proj mark_as_branches mark_next_le mark_complement clock_next_le mark_window
    clock_scaled
open Fourth.JointClock.Near (error_sum avg_mono)
open Fourth.JointClock (Design finalMark final_test row)
open Forward (initial_mass x x_nonneg dates)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
attribute [local irreducible] Restart.family central Restart.total Restart.booked Restart.clock pending

variable {A : Finset BWord} {α β : BWord → ℝ} {j i t q K : ℕ} {F : ℕ → ℝ} {c : Design}



set_option exponentiation.threshold 390000
variable {N S : ℕ} {ξ : ℝ}


noncomputable def launch (K S : ℕ) : ℝ := 1-debt K S

theorem launch_test (K : ℕ) : ForecastTest (launch K) := by
  intro S
  exact ⟨sub_nonneg.mpr ((debt_test K) S).2,sub_le_self _ ((debt_test K) S).1⟩

private theorem dates92 : d 92=88023 ∧ lo 92=13104 ∧ nextQ 92=14730 := by
  decide +kernel

private theorem physical (hS : S ∈ window 92) : 162942 ≤ S := by
  rw [mem_window,dates92.1,dates92.2.1] at hS
  omega

private theorem payment (hK : 754500 ≤ K) (hS : S ∈ window 92) :
    1-waitAvg (nextQ 92) (launch K) S ≤ charge S := by
  have hv : waitAvg 14730 (launch K) S + waitAvg 14730 (debt K) S = 1 := by
    rw [waitAvg,waitAvg,← ((launch_test K).summable _ _).tsum_add ((debt_test K).summable _ _),
      ← (Marked.geometric_total 14730).tsum_eq]
    refine tsum_congr fun w => ?_
    dsimp only [launch]
    ring
  rw [dates92.2.2]
  linarith only [hv,paid hK (physical hS)]

private theorem price_bound : (0.376:ℝ) * ∑ S ∈ window 92, charge S ≤ 0.00121 := by
  let V := (window 92).image (fun i => i-162942)
  have hi : Set.InjOn (fun i : ℕ => i-162942) (window 92) := by
    intro a ha b hb h
    have := physical ha
    have := physical hb
    change a-162942=b-162942 at h
    omega
  have hg := hasSum_geometric_of_lt_one ratio_pos.le ratio_lt
  have hu : (∑ i ∈ V, ratio^i) ≤ 57 :=
    (hg.summable.sum_le_tsum V (fun _ _ => pow_nonneg ratio_pos.le _)).trans
      (by rw [hg.tsum_eq];norm_num [ratio])
  have he : (∑ i ∈ V, ratio^i) = ∑ S ∈ window 92, ratio^(S-162942) :=
    Finset.sum_image hi
  rw [he] at hu
  unfold charge
  rw [← mul_sum]
  linarith only [hu]

private theorem wide_row {j : ℕ} (h : State A β t) (hj : j < 256)
    (hs : 1 - waitAvg (nextQ j) (launch K) S ≤ charge S) :
    residueAvg (nextQ j) (fun x => hist A β t j (nextQ j) S x * refDensity (nextQ j) x) -
    residueAvg (nextQ j) (fun x => hist A β t j (nextQ j) S x *
      suffixLaw (nextQ j) S (launch K) x) ≤ 0.376 * charge S := by
  have hn : ∀ x, hist A β t j (nextQ j) S x ≤ 0.376 :=
    hist_cap h.laws.seed h.laws.weighted h.laws.positive hj le_rfl S
  rw [← residueAvg_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((suffixLaw_gap (launch_test K) (nextQ j) S).trans_le hs) (by norm_num : (0:ℝ)≤0.376))
  refine (residueAvg_mono (g := fun x => 0.376*(refDensity (nextQ j) x -
    suffixLaw (nextQ j) S (launch K) x)) ?_).trans_eq ?_
  · intro x
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (hn x)
      (sub_nonneg.mpr (suffixLaw_le_ref (launch_test K) _ _ _))
  rw [residueAvg_def,residueAvg_def,← mul_sum,mul_left_comm]


theorem retained (h : State A β t) (hK : 754500 ≤ K) :
    0.938 * total A β t 144 - 0.00121 ≤ Restart.clock A β t 93 (launch K) := by
  have h₀ := clock_next_le h.laws.seed h.laws.weighted h.laws.decreasing t
    (by decide : 30 ≤ 92) (by decide) (launch_test K)
  have hd := sum_le_sum (fun S hS =>
    wide_row h (S:=S) (by decide : 92 < 256) (payment hK hS))
  rw [sum_sub_distrib,← mul_sum] at hd
  have ht := initial_mass h
  have hf : booked A β t 93 = booked A β t 92 + drops A β t 92 := by
    unfold booked
    exact sum_range_succ _ 92
  have he : total A β t 93 = M A β t 93 + booked A β t 93 := by rw [total]
  change 0.938 * total A β t 144 ≤ total A β t 93 at ht
  rw [he,hf] at ht
  change booked A β t 92 + _ ≤ Restart.clock A β t 93 (launch K) + (_ -
    (M A β t 93 + drops A β t 92)) at h₀
  linarith only [ht,h₀,hd,price_bound]

theorem launch_price (h : State A β t) (hK : 754500 ≤ K) :
    (1/2 + 200*x K) * (0.938 * total A β t 144) - 0.000906 ≤
      Restart.clock A β t 93 (waitAvg (K - 102753) (edge K)) := by
  have hu := gain_high hK
  have hp := clock_scaled h.laws.weighted (by decide : 93 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) (hu.trans (by norm_num))
    (launch_test K) ((edge_test K).avg (K-102753)) (gain_apply K)
  have hh := mul_le_mul_of_nonneg_left (retained h hK)
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (gain_low K))
  unfold gain at hp hh hu
  linarith only [hp,hh,hu]

#print axioms launch_price

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Air
end
