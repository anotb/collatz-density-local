module
public import D37DeltaWinterEarly
public import ClockFees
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


open Lower (cut cut_test early_total pointwise)
open Shorter (uniform_tail)

variable {S : ℕ} {G : ℕ → ℝ}

private theorem short_total (h : State A β t) (hl : 124 ≤ j) (hu : j ≤ 138) :
    M A β t j ≤ 2 * total A β t 144 := by
  refine (M_le_total h.laws.decreasing t (by omega)).trans ?_
  linarith only [early_total h (by omega) (by omega : j < 144), h.floor]

theorem dates_high (hl : 124 ≤ j) (hu : j ≤ 138) :
    370066 ≤ d (j+3) ∧ curQ j ≤ 324740 ∧
      hi j ≤ 90000 ∧ lo j + hi j + 1 ≤ 200000 := by
  interval_cases j <;> decide +kernel

private theorem gap (hl : 124 ≤ j) (hu : j ≤ 138) (hf : ForecastTest F) (hs : S ∈ window j) :
    waitAvg (curQ j) F S - waitAvg (curQ j) (cut (d (j+3)) F) S ≤ 1 / 10^10 := by
  let n := curQ j
  have ht := (dates_high hl hu).2
  rw [mem_window] at hs
  have he : d j + n = d (j+3) := Nat.add_sub_of_le (d_le (by omega) (by omega))
  have hg := cut_test (d (j+3)) hf
  have hh := finishBy_test (2*n+10000)
  have h (i : ℕ) : F (S+i) - cut (d (j+3)) F (S+i) ≤ 1 - finishBy (2*n+10000) (0+i) := by
    unfold cut finishBy
    split_ifs <;> first | omega | linarith only [(hf (S+i)).2]
  refine le_trans ?_ (Sharp.late_tail n ht.1)
  have hs' := Marked.geometric_total n
  change waitAvg n _ _ - waitAvg n _ _ ≤ _
  rw [waitAvg,waitAvg,waitAvg,← hs'.tsum_eq,
    ← (hf.summable n S).tsum_sub (hg.summable n S), ← hs'.summable.tsum_sub (hh.summable n 0)]
  refine ((hf.summable n S).sub (hg.summable n S)).tsum_le_tsum (fun w => ?_)
    (hs'.summable.sub (hh.summable n 0))
  simpa only [mul_sub,mul_one] using mul_le_mul_of_nonneg_left (h w.val.valSum)
    (by positivity : 0 ≤ ((2:ℝ)^w.val.valSum)⁻¹)

private theorem trim_row (h : State A α t) (hl : 124 ≤ j) (hu : j ≤ 138) (hf : ForecastTest F)
    (hs : S ∈ window j) :
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x *
      suffixLaw (curQ j) S F x) -
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x *
      suffixLaw (curQ j) S (cut (d (j+3)) F) x) ≤ 1 / 10^10 := by
  have hj : j < 256 := by omega
  have hn : ∀ x, hist A α t j (curQ j) S x ≤ 1 := fun x =>
    (hist_cap h.laws.seed h.laws.weighted h.laws.positive hj
      (cur_le_next hj) S x).trans (by norm_num)
  have hd := gap hl hu hf hs
  rw [← suffixLaw_avg hf, ← suffixLaw_avg (cut_test _ hf), ← residueAvg_sub] at hd
  rw [← residueAvg_sub]
  refine le_trans (residueAvg_mono fun x => ?_) hd
  rw [← mul_sub]
  refine mul_le_of_le_one_left (sub_nonneg.mpr ?_) (hn x)
  have hc := suffixLaw_scaled (a := 1) (cut_test (d (j+3)) hf) hf
    (fun i => by rw [one_mul,cut]; split; exact le_rfl; exact (hf i).1)
    (curQ j) S x
  rwa [one_mul] at hc

private theorem trim_loss (h : State A α t) (hl : 124 ≤ j) (hu : j ≤ 138) (hf : ForecastTest F) :
    Restart.clock A α t j F ≤
      Restart.clock A α t j (cut (d (j+3)) F) + 0.00002 := by
  have hc : ((window j).card : ℝ) ≤ 200000 := by
    rw [card_window (by omega)]
    exact_mod_cast (dates_high hl hu).2.2.2
  have hd := sum_le_sum (fun S hS => trim_row h hl hu hf (S := S) hS)
  rw [sum_sub_distrib,← mark_hist h.laws.seed α t (by omega : j ≤ 256)
    F,← mark_hist h.laws.seed α t (by omega : j ≤ 256)
    (cut (d (j+3)) F),sum_const,nsmul_eq_mul] at hd
  unfold Restart.clock
  linarith only [hd,hc]

private theorem uniform (h : State A β t) (hl : 124 ≤ j) (hu : j ≤ 138)
    (hf : ForecastTest F) (hg : ForecastTest G) (hs : ∀ S, F S ≤ G S + 0.001) :
    Restart.clock A β t j F ≤ Restart.clock A β t j G + 0.001 * M A β t j := by
  rw [Restart.clock,Restart.clock,Restart.mark,Restart.mark,M,look_zero (by omega),
    mul_sum,add_right_comm,← sum_add_distrib]
  refine add_le_add (sum_le_sum fun u hu' => ?_) le_rfl
  rw [value_zero,continuation,← mul_assoc (scale * β u) (rawTerm t u),
    mul_left_comm (0.001:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (pointwise hf hg hs _ _ _)
    (mul_nonneg (mul_nonneg (by unfold scale; positivity)
      (h.laws.weighted j (by omega) u hu').1) (rawTerm_nonneg _ _))

theorem clip (h : State A β t) (hl : 124 ≤ j) (hu : j ≤ 138)
    (hk : d (j+3) ≤ K) (hK : K ≤ 400000000) :
    Restart.clock A β t j (waitAvg (K - d (j+3)) (edge K)) ≤
    Restart.clock A β t j (waitAvg (K - d (j+3)) (finalMark design K)) +
      0.002 * total A β t 144 + 0.00002 := by
  have hf := (edge_test K).avg (K - d (j+3))
  have hg := (final_test design K).avg (K - d (j+3))
  have h₁ := trim_loss h hl hu hf
  have h₂ := uniform h hl hu (cut_test _ hf) hg (uniform_tail hk hK)
  linarith only [h₁,h₂,short_total h hl hu]


def price (j : ℕ) : ℕ :=
  if j < 125 then JointClock.Early.coeff j else Half.Ledger.coeff j

private theorem final_band (hp : ForecastPower.Primitive) (hl : 124 ≤ j) (hu : j < 253)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (S : ℕ) (hf : ForecastTest F) :
    BandBound (curQ j) q (suffixLaw q S F)
      (Half.Ledger.total j 8 / (1000000000000000000000000 : ℝ)) (2 * (16 / 2 ^ 44)) := by
  rcases lt_or_ge j 125 with hj|hj
  · exact JointClock.Early.bands hp (by omega) hj hq hqt S hf
  · exact Half.Ledger.bands hp hj hu hq hqt S hf

private theorem final_square (hl : 124 ≤ j) (hu : j < 253) :
    √(0.376 * (window j).card * (Half.Ledger.total j 8 / (1000000000000000000000000 : ℝ))) ≤
      price j / (1000000000000 : ℝ) := by
  unfold price
  split
  · exact JointClock.Early.square (by omega) (by omega)
  · exact Half.Ledger.square (by omega) hu

private theorem pairing (h : State A β t) (hl : 124 ≤ j) (hu : j < 253)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (hf : ForecastTest F)
    {δ : ℝ} (hδ : |δ| ≤ forecastF j) :
    Restart.clock A β t j (waitAvg (q - curQ j) F) ≤
      booked A β t j + (∑ S ∈ window j, residueAvg q
        (fun x => hist A β t j q S x * suffixLaw q S F x)) - δ +
      (Sharp.Rates.charge price (j+1) - Sharp.Rates.charge price j) * total A β t 144 := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A β t j q i x ∧
      hist A β t j q i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.laws.weighted hj.le _ _ i x, hist_cap h.laws.seed h.laws.weighted
      h.laws.positive hj hqt i x⟩
  have hh := error_step (δ := δ) (r := Half.Ledger.fixed j)
    (f' := fun i => suffixLaw q i F) (b := 16 / 2 ^ 44)
    hq ha (fun i _ => final_band h.prim hl hu hq hqt i hf)
    (B_hist h.laws.seed β t hj.le q) rfl rfl (final_square hl hu) (add_le_add le_rfl hδ)
  have ht := clock_proj h.laws.seed β t hj.le hq hf
  have hd := Sharp.Rates.relative price (by omega : 103 ≤ j) hu h.floor (h.parent (by omega) hu)
  change (price j / (1000000000000 : ℝ)) * √(B A β t j) + Half.Ledger.fixed j ≤ _ at hd
  linarith only [ht, (abs_le.mp hh).1,hd]


theorem final_step (h : State A β t) (hl : 124 ≤ j) (hu : j ≤ 138)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    Restart.clock A β t j (waitAvg (K - d (j+3)) (finalMark c K)) ≤
      booked A β t j + pending c A β t j K +
      (Sharp.Rates.step price j / (100000000000000 : ℝ)) * total A β t 144 := by
  have hq : curQ j ≤ K - d j := Nat.sub_le_sub_right hk _
  have hqt : K - d j ≤ nextQ j := Nat.sub_le_sub_right hK _
  have hp := pairing h hl (by omega) hq hqt (final_test c K) (δ := 0)
    (by simpa using forecastF_nonneg j)
  have h₁ : d j ≤ d (j+3) := d_le (by omega) (by omega)
  rw [show K - d j - curQ j = K - d (j+3) by unfold curQ; omega,
    hist_pair_sum h.laws.seed β t (by omega : j ≤ 256) (K - d j)
      (fun S => suffixLaw (K - d j) S (finalMark c K)),sub_zero] at hp
  simp only [pending,row,branch,mul_assoc] at hp ⊢
  rw [Sharp.Rates.charge,Sharp.Rates.charge,Sharp.Rates.cumulative,
    ite_eq_right (by omega),Nat.cast_add] at hp
  linarith only [hp]

#print axioms clip
#print axioms final_step
end CollatzLocal.Narrow.DensityRoute.Port.Clock.Cross
end
