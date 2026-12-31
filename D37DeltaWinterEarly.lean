module
public import D37DeltaWinterCentral
import all D37Clock29Visit
import all D37ForwardVisit
import all D37ClockLower
import all BookingIntegration
import all ClockFinish

/-! For earlier dates use the charge only up to that date, and
restore the original bound past the changeover. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Earlier

open Forward (x x_nonneg dates)
open Shorter (initial initial_test edge edge_test design clip start)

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
open Forward (deletion parent initial_mass)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] Restart.family central Restart.total Restart.booked Restart.clock pending

variable {A : Finset BWord} {α β : BWord → ℝ} {j i t q K : ℕ} {F : ℕ → ℝ} {c : Design}



set_option exponentiation.threshold 390000
set_option maxHeartbeats 3000000
variable {N : ℕ} {ξ : ℝ}

section
open Forward.Rates

theorem costs : cumulative base 143 ≤ 28610000000000 ∧
    cumulative linear 143 ≤ 28220000000000000 := by decide +kernel

theorem early (K : ℕ) (hu : j ≤ 143) :
    charge K j - charge K 93 ≤ 0.2861 + 282.2 * x K := by
  have h : (cumulative base j : ℝ) ≤ 28610000000000 := by
    exact_mod_cast (increasing base hu).trans costs.1
  have h' : (cumulative linear j : ℝ) ≤ 28220000000000000 := by
    exact_mod_cast (increasing linear hu).trans costs.2
  unfold charge
  rw [show cumulative base 93 = 0 by decide +kernel,show cumulative linear 93 = 0 by decide +kernel,
    Nat.cast_zero]
  linarith only [h,mul_le_mul_of_nonneg_right h' (x_nonneg K)]
end

theorem transport (h : State A α t) (hl : 139 ≤ j) (hu : j ≤ 143)
    (hk : d (j+3) ≤ K) (hK : 102753 < K) :
    Restart.clock A α t 93 (waitAvg (K - 102753) (edge K)) ≤
      Restart.clock A α t j (waitAvg (K - d (j+3)) (edge K)) +
      (0.2861 + 282.2 * x K) * total A α t 144 := by
  have hs := Shorter.compare h (le_refl 93) (by omega : 93 ≤ j) (by omega) hk hK
  rw [dates.2.1] at hs
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (early K hu) (by linarith only [h.floor])))

theorem floor_date : d (139+3) = 742384 := by decide +kernel

theorem positive (h : State A β t) (hl : 139 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.00465 ≤ booked A β t j + pending design A β t j K := by
  rcases lt_or_ge j 144 with hj|hj
  · have il : 129 ≤ j := by omega
    have hmin : 742384 ≤ K := floor_date.ge.trans
      ((d_le (by omega : 139+3 ≤ j+3) (by omega)).trans hk)
    have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
      (Mid.final_date.trans_le (by decide)))
    have hs := transport h hl (by omega) hk (by omega)
    have hz := clock_scaled h.laws.weighted (by decide : 93 ≤ 256)
      (booked_nonneg h.laws.decreasing t (by decide)) (gain_le hmin)
      initial_test ((edge_test K).avg (K - 102753)) (gain hmin)
    have hb := clip h il (by omega) hk hmax
    have hm : 0 ≤ total A β t 144 := by linarith only [h.floor]
    have ht := (State.LaterPart.transport (c := design) h il (le_refl j) hu hk hK).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by simpa only [min_eq_left (by omega : j≤155)] using Lower.Rates.later il hu) hm))
    have hx := x_nonneg K
    have hg := mul_le_mul_of_nonneg_left (Shorter.start h)
      (by linarith only [hx] : 0 ≤ 1 / 2 + 299 * x K)
    have h₀ : (799:ℝ) ≤ √((K-102753:ℕ):ℝ) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast (by omega : 799^2 ≤ K-102753)
    have hu' : x K ≤ 1/799 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<799) h₀
    linarith only [hs,hz,hb,ht,hg,h.floor,gain_le hmin,mul_le_mul_of_nonneg_right hu' hm]
  · exact Shorter.positive h hj hu hk hK
open Fourth.Book (stopped level_low level_high)

theorem both (hp : ForecastPower.Primitive) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^293338*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 15499 120 N t ∧ Heads 15499 N t := by
  have hA : Seed A := ⟨ξ,ha⟩
  let α := fun _ : BWord => (1 : ℝ)
  have hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1 := fun _ _ => ⟨zero_le_one,le_rfl⟩
  have h₁ := level_low ht hn
  have h₂ := level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  have hc : (15499 : ℝ) = design.E := by norm_num [design]
  obtain ⟨j,hj,a⟩ := JointClock.date_exists (c := design) (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 139 ≤ 252)
    (by rw [floor_date]; push_cast; linarith only [h₁,hc])
  refine date_visit a (by omega) (by linarith only [h₂]) hA ha hxi hα ht
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 1200 ≤ 293338))).trans hn) ?_
  have hw := stopped_weighted hA hα N t
  have hm := stopped_decreasing hA hα N t
  have hs := stopped_seed hA (by linarith only [h₁] : 14607 ≤ crossingLevel N t) α
  exact positive ⟨hp,forecast_laws67 hp hA hw hm ht,h _ hw hm hs⟩ hj a.index a.low a.high

theorem visit (hp : ForecastPower.Primitive) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^293338*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 15499 120 N t := (both hp ha hxi ht hn hu h).1

#print axioms positive
#print axioms both
#print axioms visit

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Earlier
end