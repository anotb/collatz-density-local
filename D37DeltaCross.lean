module
public import D37DeltaCrossClip
public import D37DeltaCrossBooking
public import D37DeltaCrossWait
import all D37Clock29Visit
import all D37ForwardVisit
import all D37ClockLower
import all BookingIntegration
import all ClockFinish

/-! For earlier dates use the charge only up to that date, and
restore the original bound past the changeover. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Cross

open Forward (x x_nonneg dates)
open Shorter (initial initial_test edge edge_test design start)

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


open Forward.Rates

def Budget (j a b r : ℕ) : Prop :=
  cumulative base j ≤ a*1000000000 ∧
  cumulative linear j ≤ b*1000000000000 ∧
  Sharp.Rates.step price j ≤ r*1000000000

private theorem early_charge (K : ℕ) {a b r : ℕ} (hz : Budget j a b r) :
    charge K j - charge K 93 ≤ (a:ℝ)/100000 + (b:ℝ)/100*x K := by
  have h : (cumulative base j : ℝ) ≤ (a:ℝ)*1000000000 := by exact_mod_cast hz.1
  have h' : (cumulative linear j : ℝ) ≤ (b:ℝ)*1000000000000 := by exact_mod_cast hz.2.1
  unfold charge
  rw [show cumulative base 93 = 0 by decide +kernel,show cumulative linear 93 = 0 by decide +kernel,
    Nat.cast_zero]
  linarith only [h,mul_le_mul_of_nonneg_right h' (x_nonneg K)]

private theorem transport (h : State A α t) (hl : 124 ≤ j) (hu : j ≤ 138)
    (hk : d (j+3) ≤ K) (hK : 102753 < K) {a b r : ℕ} (hz : Budget j a b r) :
    Restart.clock A α t 93 (waitAvg (K - 102753) (edge K)) ≤
      Restart.clock A α t j (waitAvg (K - d (j+3)) (edge K)) +
      ((a:ℝ)/100000 + (b:ℝ)/100*x K) * total A α t 144 := by
  have hs := Shorter.compare h (le_refl 93) (by omega : 93 ≤ j) (by omega) hk hK
  rw [dates.2.1] at hs
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (early_charge K hz) (by linarith only [h.floor])))

private theorem estimate (h : State A β t) (hl : 124 ≤ j) (hu : j ≤ 138)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) (hmin : 383390 ≤ K)
    {a b r H L T D : ℕ} (v : Good D H L T)
    (hn : D+1380 ≤ 2*(K-102753)) (hz : Budget j a b r) :
    x K * total A β t 144 ≤ 1/(T:ℝ) * total A β t 144 ∧
    1/2 + (H:ℝ)/100*x K ≤ 1 ∧
    (1/2 + (H:ℝ)/100*x K) * (0.938 * total A β t 144 - 0.00034) ≤
      booked A β t j + pending design A β t j K +
      (0.002 + (a:ℝ)/100000 + (b:ℝ)/100*x K + (r:ℝ)/100000) * total A β t 144 + 0.00002 := by
  have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
    (Mid.final_date.trans_le (by decide)))
  obtain ⟨hx,hg,he⟩ := lower v (by omega : 300000 ≤ K) hn
  have hs := transport h hl hu hk (by omega) hz
  have hw := clock_scaled h.laws.weighted (by decide : 93 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) hg
    initial_test ((edge_test K).avg (K - 102753)) he
  have hb := clip h hl hu hk hmax
  have hm : 0 ≤ total A β t 144 := by linarith only [h.floor]
  have ht := final_step (c := design) h hl hu hk hK
  have hp : (Sharp.Rates.step price j:ℝ) ≤ (r:ℝ)*1000000000 := by exact_mod_cast hz.2.2
  have hx' := x_nonneg K
  have hl' := mul_le_mul_of_nonneg_left (Shorter.start h)
    (add_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg H) (by norm_num : (0:ℝ) ≤ 100)) hx'))
  refine ⟨mul_le_mul_of_nonneg_right hx hm,hg,?_⟩
  linarith only [hs,hw,hb,ht,hl',mul_le_mul_of_nonneg_right hp hm]

private theorem group124 (h : State A β t) (hl : 124 ≤ j) (hu : j ≤ 124)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) (hmin : 383390 ≤ K) :
    0.00265 ≤ booked A β t j + pending design A β t j K := by
  have hb : Budget j 26895 26455 3338 := by
    unfold Budget
    interval_cases j; decide +kernel
  obtain ⟨hx,hg,he⟩ := estimate h (by omega) (by omega) hk hK hmin good124 (by omega) hb
  norm_num only [Nat.cast_ofNat] at hx hg he
  linarith only [hx,hg,he,h.floor]

private theorem group125 (h : State A β t) (hl : 125 ≤ j) (hu : j ≤ 126)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) (hmin : 383390 ≤ K) :
    0.00265 ≤ booked A β t j + pending design A β t j K := by
  have hb : Budget j 27233 26804 2656 := by
    unfold Budget
    interval_cases j <;> decide +kernel
  have hm : 388371 ≤ K := by
    have hd : 388371 ≤ d (125+3) := by decide +kernel
    exact hd.trans ((d_le (by omega : 125+3 ≤ j+3) (by omega)).trans hk)
  obtain ⟨hx,hg,he⟩ := estimate h (by omega) (by omega) hk hK hmin good125 (by omega) hb
  norm_num only [Nat.cast_ofNat] at hx hg he
  linarith only [hx,hg,he,h.floor]

private theorem group127 (h : State A β t) (hl : 127 ≤ j) (hu : j ≤ 128)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) (hmin : 383390 ≤ K) :
    0.00265 ≤ booked A β t j + pending design A β t j K := by
  have hb : Budget j 27522 27103 2189 := by
    unfold Budget
    interval_cases j <;> decide +kernel
  have hm : 424360 ≤ K := by
    have hd : 424360 ≤ d (127+3) := by decide +kernel
    exact hd.trans ((d_le (by omega : 127+3 ≤ j+3) (by omega)).trans hk)
  obtain ⟨hx,hg,he⟩ := estimate h (by omega) (by omega) hk hK hmin good127 (by omega) hb
  norm_num only [Nat.cast_ofNat] at hx hg he
  linarith only [hx,hg,he,h.floor]

private theorem group129 (h : State A β t) (hl : 129 ≤ j) (hu : j ≤ 138)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) (hmin : 383390 ≤ K) :
    0.00265 ≤ booked A β t j + pending design A β t j K := by
  have hb : Budget j 28388 27996 1778 := by
    unfold Budget
    interval_cases j <;> decide +kernel
  have hm : 465529 ≤ K := by
    have hd : 465529 ≤ d (129+3) := by decide +kernel
    exact hd.trans ((d_le (by omega : 129+3 ≤ j+3) (by omega)).trans hk)
  obtain ⟨hx,hg,he⟩ := estimate h (by omega) (by omega) hk hK hmin good129 (by omega) hb
  norm_num only [Nat.cast_ofNat] at hx hg he
  linarith only [hx,hg,he,h.floor]


theorem positive (h : State A β t) (hl : 124 ≤ j) (hu : j ≤ 138)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) (hmin : 383390 ≤ K) :
    0.00265 ≤ booked A β t j + pending design A β t j K := by
  rcases le_or_gt j 124 with h₁|h₁
  · exact group124 h hl h₁ hk hK hmin
  rcases le_or_gt j 126 with h₂|h₂
  · exact group125 h (by omega) h₂ hk hK hmin
  rcases le_or_gt j 128 with h₃|h₃
  · exact group127 h (by omega) h₃ hk hK hmin
  exact group129 h (by omega) hu hk hK hmin

open Fourth.Book (stopped level_low level_high)

theorem visit (hp : ForecastPower.Primitive) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^143999*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 15499 120 N t := by
  have hA : Seed A := ⟨ξ,ha⟩
  let α := fun _ : BWord => (1 : ℝ)
  have hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1 := fun _ _ => ⟨zero_le_one,le_rfl⟩
  have h₁ := level_low ht hn
  have h₂ := level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  have hc : (15499 : ℝ) = design.E := by norm_num [design]
  obtain ⟨j,hj,a⟩ := JointClock.date_exists (c := design) (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 124 ≤ 252)
    (by rw [show d (124+3) = 370066 by decide +kernel]; push_cast; linarith only [h₁,hc])

  have hw := stopped_weighted hA hα N t
  have hm := stopped_decreasing hA hα N t
  have hs := stopped_seed hA (by linarith only [h₁] : 14607 ≤ crossingLevel N t) α
  have state : State A (stopped A α N t) t :=
    ⟨hp,forecast_laws67 hp hA hw hm ht,h _ hw hm hs⟩
  have hn' := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 1200 ≤ 143999))).trans hn
  rcases le_or_gt j 138 with hmax|hhi
  · have he := JointClock.horizon_le (c:=design) N t
    have hb := mul_le_mul_of_nonneg_right clockGamma_bounds.2.le
      (Nat.cast_nonneg (α:=ℝ) (JointClock.horizon design N t))
    have hfloor : 383390 ≤ JointClock.horizon design N t := by
      exact_mod_cast (show (383390:ℝ) ≤ JointClock.horizon design N t by linarith only [h₁,hc,he,hb])
    exact date_visit a hj hmax (by linarith only [h₂]) hA ha hxi hα ht hn'
      (positive state hj hmax a.low a.high hfloor)
  exact (Clock.date_visit a (by omega) (by linarith only [h₂]) hA ha hxi hα ht hn'
    (Earlier.positive state (by omega) a.index a.low a.high)).1

#print axioms positive
#print axioms visit
end CollatzLocal.Narrow.DensityRoute.Port.Clock.Cross
end
