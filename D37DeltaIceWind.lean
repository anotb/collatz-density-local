module
public import D37DeltaIceWindStart
public import D37DeltaIceWindCompare
import all D37Clock29Visit
import all D37ForwardVisit
import all D37ClockLower
import all BookingIntegration
import all ClockFinish

/-! A deficit measured at date 93 is charged against all continuations
from date 92 before taking a square root. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Wind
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

theorem later (h : State A β t) (fund : 0.0429 ≤ total A β t 144) (hl : 144 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.00024 ≤ booked A β t j + pending design A β t j K := by
  let i := min j 155
  have il : 129 ≤ i := by unfold i; omega
  have iu : i ≤ 155 := min_le_right _ _
  have hi : i ≤ j := min_le_left _ _
  have hbase := (d_le (by omega : i+3 ≤ j+3) (by omega)).trans hk
  have hmin : 943393 ≤ K := by
    have ht := (d_le (by omega : 144+3 ≤ j+3) (by omega)).trans hk
    rwa [show d (144+3) = 943393 by decide +kernel] at ht
  have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
    (Mid.final_date.trans_le (by decide)))
  have hs := transport h fund il iu hbase (by omega)
  have h₀ : 754500 ≤ K := by omega
  have hz := launch_price h h₀
  have hb := clip h il iu hbase hmax
  have hm : 0 ≤ total A β t 144 := by linarith only [h.floor]
  have ht := (State.LaterPart.transport (c := design) h il hi hu hk hK).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Lower.Rates.later (by omega : 129 ≤ j) hu) hm))
  have he : (916:ℝ) ≤ √((K-102753:ℕ):ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by omega : 916^2 ≤ K-102753)
  have hc : x K ≤ 1/916 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<916) he
  linarith only [hs,hz,hb,ht,fund,mul_le_mul_of_nonneg_right hc hm]


private theorem final_cost (hl : 139 ≤ j) (hu : j ≤ 143) :
    Sharp.Rates.charge Half.Ledger.coeff (j+1) - Sharp.Rates.charge Half.Ledger.coeff j ≤ 0.0065 := by
  have hn : Sharp.Rates.step Half.Ledger.coeff j ≤ 650000000000 := by
    interval_cases j <;> decide +kernel
  have h : (Sharp.Rates.step Half.Ledger.coeff j:ℝ) ≤ 650000000000 := by exact_mod_cast hn
  rw [Sharp.Rates.charge,Sharp.Rates.charge,Sharp.Rates.cumulative,ite_eq_right (by omega),Nat.cast_add]
  linarith only [h]

theorem positive (h : State A β t) (fund : 0.0429 ≤ total A β t 144) (hl : 139 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) (hmin : 754500 ≤ K) :
    0.00024 ≤ booked A β t j + pending design A β t j K := by
  rcases lt_or_ge j 144 with hj|hj
  · have il : 129 ≤ j := by omega
    have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
      (Mid.final_date.trans_le (by decide)))
    have hm : 0 ≤ total A β t 144 := by linarith only [h.floor]
    have hs := compare h fund (le_refl 93) (by omega : 93 ≤ j) (by omega) hk (by omega)
    rw [dates.2.1] at hs
    have he := hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Earlier.early K (by omega : j ≤ 143)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.86) hm)))
    have hz := launch_price h hmin
    have hb := clip h il (by omega) hk hmax
    have ht := (State.LaterPart.transport (c := design) h il (le_refl j) hu hk hK).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (final_cost hl (by omega)) hm))
    linarith only [he,hz,hb,ht,fund,mul_le_mul_of_nonneg_right (cutoff hmin) hm]
  exact later h fund hj hu hk hK

open Fourth.Book (stopped level_low level_high)

theorem visit (hp : ForecastPower.Primitive) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^300000*t ≤ N) (hu : N < 2^150000000*t)
    (h : ∀ β : BWord → ℝ, Weighted A β → (∀ u ∈ A, β u = 1) →
      Funded (total A β t) (B A β t)) : Visit 13979 129 N t := by
  have hA : Seed A := ⟨ξ,ha⟩
  let α := fun _ : BWord => (1 : ℝ)
  have hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1 := fun _ _ => ⟨zero_le_one,le_rfl⟩
  have h₁ := level_low ht hn
  have h₂ := level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  have hc : (13979 : ℝ) = design.E := by norm_num [design]
  obtain ⟨j,hj,a⟩ := JointClock.date_exists (c := design) (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 139 ≤ 252)
    (by rw [Earlier.floor_date]; push_cast; linarith only [h₁,hc])

  have he := JointClock.horizon_le (c:=design) N t
  have hb := mul_le_mul_of_nonneg_right clockGamma_bounds.2.le
    (Nat.cast_nonneg (α:=ℝ) (JointClock.horizon design N t))
  have hfloor : 754500 ≤ JointClock.horizon design N t := by
    exact_mod_cast (show (754500:ℝ) ≤ JointClock.horizon design N t by linarith only [h₁,hc,he,hb])
  refine Breeze.date_visit a (by omega) (by linarith only [h₂]) hA ha hxi hα ht
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 1200 ≤ 300000))).trans hn) ?_
  have hw := stopped_weighted hA hα N t
  have hm := stopped_decreasing hA hα N t
  have hs := stopped_seed hA (by linarith only [h₁] : 14607 ≤ crossingLevel N t) α
  have base := h _ hw hs
  have st : State A (stopped A α N t) t := ⟨hp,forecast_laws67 hp hA hw hm ht,
    (Mixed.restart67 hA hw hm ht base.basic).1⟩
  exact positive st (floor st base) hj a.index a.low a.high hfloor

theorem window (hp : ForecastPower.Primitive) (rates : Calendar.Reweight40.Rates)
    (ht : 1 ≤ t) (pass : Calendar.Raised.Pass 0 (t%3^1560)) (hn : 2^300000*t ≤ N) :
    Fourth.Visit 13979 129 N t := by
  obtain ⟨A,ξ,hA,_,hξ,hs⟩ := opening rates ht pass
  rcases lt_or_ge N (2^150000000*t) with hmid|hlate
  · exact visit hp hA hξ ht hn hmid hs
  have hw := Restart.one_weighted A
  obtain ⟨lo,hi⟩ := Mixed.restart67 ⟨ξ,hA⟩ hw
    (Restart.inherited_decreasing (Restart.one_inherited A)) ht
    (hs _ hw (fun _ _ => rfl)).basic
  have h : Fourth.Visit 13979 120 N t :=
    Fourth.Wide.weaken (Restart.late_visit67 hp hA hξ ht lo hi hlate) (by decide)
  obtain ⟨V,hv,hh⟩ := h
  exact ⟨V,le_trans (by norm_num : (3:ℝ)/2^129 ≤ 3/2^120) hv,hh⟩

#print axioms positive
#print axioms visit
#print axioms window

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Wind
end
