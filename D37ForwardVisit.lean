module

public import D37ForwardLedger
import all D37Clock
import all D37ClockLower
import all ClockFinish
import all BookingIntegration
import Level.Five.GateNarrowForecastEndpoint

/-! Charge the affine early comparison against the stage 144 population.
After the switch use the existing arbitrary-test estimates. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward.Rates

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Fourth Active
open Ledger (intercept tilt)
open Sharp.Rates (excess)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def factor (j : ℕ) : ℕ := if j < 144 then 585 else 740

def base (j : ℕ) := factor j * intercept j + 3200 * (ForecastLedger.f j + excess j)
def linear (j : ℕ) := factor j * tilt j
def cumulative (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if j < 93 then 0 else cumulative p j + p j

noncomputable def charge (K j : ℕ) :=
  ((cumulative base j : ℝ) + cumulative linear j * x K) / 100000000000000

theorem costs : cumulative base 155 ≤ 29000000000000 ∧
    cumulative linear 155 ≤ 28600000000000000 := by decide +kernel

def changeCost (j : ℕ) := 585 * ForecastPower.e j + 3200 * ForecastLedger.f j
noncomputable def scalar (j : ℕ) := (cumulative changeCost j:ℝ) / 100000000000000

theorem scalar_step {j : ℕ} (hl : 93 ≤ j) :
    5.85 * ForecastPower.coeff j + 32 * forecastF j = scalar (j+1) - scalar j := by
  rw [scalar,scalar,cumulative,ite_eq_right (by omega),changeCost,ForecastPower.coeff,forecastF]
  push_cast
  ring

theorem scales : (∀ i < 144, 90 ≤ i → 100 * ForecastPower.y i ≤ 108 * ForecastPower.y 144) ∧
    cumulative changeCost 144 ≤ 6200000000000 := by decide +kernel

private theorem increasing (p : ℕ → ℕ) : Monotone (cumulative p) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [cumulative]
  split
  · rename_i hj
    cases j with
    | zero => simp [cumulative]
    | succ j => rw [cumulative,ite_eq_left (by omega)]
  exact Nat.le_add_right _ _

theorem early {j : ℕ} (K : ℕ) (hu : j ≤ 155) :
    charge K j - charge K 93 ≤ 0.290 + 286 * x K := by
  have h : (cumulative base j : ℝ) ≤ 29000000000000 := by
    exact_mod_cast (increasing base hu).trans costs.1
  have h' : (cumulative linear j : ℝ) ≤ 28600000000000000 := by
    exact_mod_cast (increasing linear hu).trans costs.2
  unfold charge
  rw [show cumulative base 93 = 0 by decide +kernel,show cumulative linear 93 = 0 by decide +kernel,
    Nat.cast_zero]
  linarith only [h,mul_le_mul_of_nonneg_right h' (x_nonneg K)]

variable {j : ℕ} {m b : ℝ}

theorem debit (K : ℕ) (hl : 93 ≤ j) (hu : j < 155) :
    factor j / (100 : ℝ) * Ledger.slope K j + 32 * Smooth.Ledger.fixed j ≤
      charge K (j+1) - charge K j := by
  have h₀ : 376 * (lo j + hi j + 1) * 16 * 1000000000000 ≤ excess j * (1000*2^44) := by
    rw [excess]
    omega
  have he : (376 : ℝ) * ((lo j : ℝ) + hi j + 1) * 16 * 1000000000000 ≤
      excess j * (1000*2^44 : ℝ) := by exact_mod_cast h₀
  rw [charge,charge,cumulative,cumulative,ite_eq_right (by omega),
    ite_eq_right (by omega),base,linear,Smooth.Ledger.fixed,card_window (by omega),forecastF,Ledger.slope]
  push_cast
  linarith only [he]

theorem relative (K : ℕ) (hl : 93 ≤ j) (hu : j < 155) (hm : 0.0318 ≤ m)
    (hb : √b ≤ factor j / (100:ℝ) * m) :
    Ledger.slope K j * √b + Smooth.Ledger.fixed j ≤
      (charge K (j+1) - charge K j) * m := by
  have hx := x_nonneg K
  have he : 0 ≤ Ledger.slope K j := by unfold Ledger.slope; positivity
  have hf : 0 ≤ Smooth.Ledger.fixed j := add_nonneg (by positivity) (forecastF_nonneg _)
  have h₀ := mul_le_mul_of_nonneg_right (debit K hl hu) (by linarith only [hm] : 0 ≤ m)
  have h₁ := mul_le_mul_of_nonneg_left hb he
  have h₂ := mul_le_mul_of_nonneg_right (by linarith only [hm] : 1 ≤ 32*m) hf
  linarith only [h₀,h₁,h₂]

#print axioms costs
#print axioms scales
#print axioms relative

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward.Rates
end

/-! A single backward test from the requested date. All 62 early
transfers act on that test with the same affine parameter. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward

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

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] Restart.family central Restart.total Restart.booked Restart.clock pending

variable {A : Finset BWord} {α β : BWord → ℝ} {j i t q K : ℕ} {F : ℕ → ℝ} {c : Design}

private theorem early_total (h : State A β t) (hl : 90 ≤ j) (hu : j < 144) :
    total A β t j ≤ 1.08 * total A β t 144 := by
  obtain ⟨v,hv,hm,hp⟩ := h.laws.early.scaled h.entry 144 (by decide) le_rfl
  have hz : (100:ℝ) * ForecastPower.y j ≤ 108 * ForecastPower.y 144 := by
    exact_mod_cast Rates.scales.1 j hu hl
  refine (hp j (by omega) (by omega)).trans ?_
  rw [hm,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hv)
  unfold ForecastPower.lower
  linarith only [hz]

private theorem parent (h : State A β t) (hl : 93 ≤ j) (hu : j < 155) :
    √(B A β t j) ≤ Rates.factor j / (100:ℝ) * total A β t 144 := by
  rcases lt_or_ge j 144 with hj | hj
  · rw [Rates.factor, ite_eq_left hj]
    push_cast
    have h₀ : 0 ≤ total A β t 144 := by linarith only [h.floor]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hb := h.laws.early.delay (j-3) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hb
    linarith only [hb,early_total h (by omega : 90 ≤ j-3) (by omega),h₀,
      mul_le_mul_of_nonneg_right h.floor h₀]
  rw [Rates.factor,ite_eq_right (by omega)]
  have h' := h.parent (by omega : 103 ≤ j) (by omega)
  rwa [Sharp.Rates.factor,ite_eq_right (by omega)] at h'

private theorem variation (h : State A β t) (hl : 93 ≤ i) (hu : i ≤ 144) :
    total A β t i ≤ total A β t 93 +
      (Rates.scalar i - Rates.scalar 93) * total A β t 144 := by
  induction i, hl using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hs := h.laws.early.step i (by omega) hu
    rw [ForecastPower.fixed_eq (Or.inr (by omega))] at hs
    have hn := ForecastPower.coeff_nonneg i
    have hp := parent h hi (by omega)
    rw [Rates.factor,ite_eq_left (by omega)] at hp
    push_cast at hp
    have hc := congrArg (fun z : ℝ => z * total A β t 144) (Rates.scalar_step hi)
    have hf := mul_le_mul_of_nonneg_right
      (by linarith only [h.floor] : 1 ≤ 32*total A β t 144) (forecastF_nonneg i)
    linarith only [ih (by omega), (le_abs_self _).trans hs, hc, hf,
      mul_le_mul_of_nonneg_left hp hn]

theorem initial_mass (h : State A β t) :
    0.938 * total A β t 144 ≤ total A β t 93 := by
  have he : Rates.scalar 144 - Rates.scalar 93 ≤ 0.062 := by
    have hr : (Rates.cumulative Rates.changeCost 144:ℝ) ≤ 6200000000000 :=
      by exact_mod_cast Rates.scales.2
    have hz : 0 ≤ (Rates.cumulative Rates.changeCost 93:ℝ) := Nat.cast_nonneg _
    unfold Rates.scalar
    linarith only [hr,hz]
  linarith only [variation h (by decide : 93 ≤ 144) le_rfl,
    mul_le_mul_of_nonneg_right he (by linarith only [h.floor] : 0 ≤ total A β t 144)]

private theorem deletion (h : Restart.ForecastLaws A α t) (hl : 93 ≤ j) (hu : j < 253) :
    |Restart.clockDeletion A α t j| ≤ forecastF j := by
  rcases lt_or_ge j 101 with hj | hj
  · have hf : endpointCost j ≤ forecastF j :=
      (le_add_of_nonneg_left (by positivity)).trans (forecast_endpoint (by omega) hj)
    have hd := (Restart.deletion_loss h.seed h.weighted h.positive
      (by omega : 25 ≤ j) (by omega : j < 256)).trans hf
    simpa only [look_zero (by omega : 30 ≤ j), law_zero, Restart.clockDeletion] using hd
  exact State.deletion h hj hu

private theorem comparison (hp : ForecastPower.Primitive) (h : Restart.ForecastLaws A α t)
    (hl : 93 ≤ j) (hu : j < 155) (hK : 102753 < K)
    (hF : F = waitAvg (K-d (j+4)) (edge K)) (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Restart.clock A α t (j+1) F +
      (Ledger.slope K j * √(B A α t j) + Smooth.Ledger.fixed j) := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A α t j (nextQ j) i x ∧
      hist A α t j (nextQ j) i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.weighted hj.le _ _ i x, hist_cap h.seed h.weighted h.positive hj le_rfl i x⟩
  have hJ : 102753 ≤ d (j+4) := by rw [← dates.2.1]; exact d_le (by omega) (by omega)
  obtain ⟨E,he,hbound⟩ := Ledger.bands hp hl hu hK hJ hF hf hm
  have hh := error_sum (E := E) (δ := Restart.clockDeletion A α t j) (r := Smooth.Ledger.fixed j)
    (f' := fun i => suffixLaw (nextQ j) i F) (b := 16 / 2 ^ 44)
    (cur_le_next hj) ha (fun i _ => he i)
    (B_hist h.seed α t hj.le (nextQ j)) rfl rfl hbound
    (add_le_add le_rfl (deletion h hl (by omega)))
  have hn := clock_next_le h.seed h.weighted h.decreasing t (by omega : 30 ≤ j) hj hf
  have ht := clock_proj h.seed α t hj.le (cur_le_next hj) hf
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j + 4) - d (j + 3) by unfold nextQ curQ; omega] at ht
  unfold Restart.clockDeletion at hh
  linarith only [ht, hn, (abs_le.mp hh).1]

private theorem step (h : State A α t) (hl : 93 ≤ j) (hu : j < 155)
    (hK : 102753 < K)
    (hF : F = waitAvg (K-d (j+4)) (edge K)) (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Restart.clock A α t (j+1) F +
      (Rates.charge K (j+1) - Rates.charge K j) * total A α t 144 := by
  have hr := Rates.relative K hl hu h.floor (parent h hl hu)
  exact (comparison h.prim h.laws (by omega) hu hK hF hf hm).trans (add_le_add le_rfl hr)

private theorem compare (h : State A α t) (hl : 93 ≤ i) (hij : i ≤ j)
    (hu : j ≤ 155) (hk : d (j+3) ≤ K) (hK : 102753 < K) :
    Restart.clock A α t i (waitAvg (K - d (i+3)) (edge K)) ≤
      Restart.clock A α t j (waitAvg (K - d (j+3)) (edge K)) +
      (Rates.charge K j - Rates.charge K i) * total A α t 144 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ht := (grid (j := j) (by omega)).later
    rw [show j+1+3 = j+4 by omega] at hk ⊢
    have hp := ih (by omega) (ht.le.trans hk)
    rw [show K - d (j+3) = d (j+4) - d (j+3) + (K - d (j+4)) by omega,
      waitAvg_add (edge_test K)] at hp
    have hs := step h (by omega : 93 ≤ j) (by omega) hK rfl
      ((edge_test K).avg (K - d (j+4))) (avg_mono (edge_test K) (edge_mono K) _)
    linarith only [hp,hs]

theorem transport (h : State A α t) (hl : 129 ≤ j) (hu : j ≤ 155)
    (hk : d (j+3) ≤ K) (hK : 102753 < K) :
    Restart.clock A α t 93 (waitAvg (K - 102753) (edge K)) ≤
      Restart.clock A α t j (waitAvg (K - d (j+3)) (edge K)) +
      (0.290 + 286 * x K) * total A α t 144 := by
  have hs := compare h (le_refl 93) (by omega : 93 ≤ j) hu hk hK
  rw [dates.2.1] at hs
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Rates.early K hu) (by linarith only [h.floor])))

variable {S : ℕ}

private theorem wide_row {j : ℕ} (h : State A β t) (hj : j < 256)
    (hs : 1 - waitAvg (curQ j) initial S ≤ 1 / 10^10) :
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x * refDensity (curQ j) x) -
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x *
      suffixLaw (curQ j) S initial x) ≤ 1 / 10^10 := by
  have hn : ∀ x, hist A β t j (curQ j) S x ≤ 1 := fun x =>
    (hist_cap h.laws.seed h.laws.weighted h.laws.positive hj
      (cur_le_next hj) S x).trans (by norm_num)
  rw [← residueAvg_sub]
  refine le_trans ?_ ((suffixLaw_gap initial_test (curQ j) S).trans_le hs)
  refine residueAvg_mono fun x => ?_
  rw [← mul_sub]
  exact mul_le_of_le_one_left
    (sub_nonneg.mpr (suffixLaw_le_ref initial_test _ _ _)) (hn x)

private theorem broad_at {j : ℕ} (h : State A β t) (hj : j < 256) (hl : 30 ≤ j)
    (hjcard : (window j).card ≤ 100000)
    (hc' : ∀ S ∈ window j, 1 - waitAvg (curQ j) initial S ≤ 1 / 10^10) :
    M A β t j ≤ Restart.mark A β t j initial + 0.00001 := by
  have he : M A β t j = ∑ S ∈ window j, residueAvg (curQ j) (fun x =>
      hist A β t j (curQ j) S x * refDensity (curQ j) x) := by
    rw [hist_pair_sum h.laws.seed β t hj.le (curQ j)
      (fun _ => refDensity (curQ j))]
    simp only [M,look_zero hl,value_zero,continuation,mul_assoc]
  have hd := sum_le_sum (fun S hS => wide_row h (S := S) hj (hc' S hS))
  rw [sum_sub_distrib,← he,← mark_hist h.laws.seed β t hj.le
    initial,sum_const,nsmul_eq_mul] at hd
  have hc : ((window j).card : ℝ) ≤ 100000 := by
    exact_mod_cast hjcard
  linarith only [hd,hc]

theorem start (h : State A β t) :
    0.938 * total A β t 144 - 0.00001 ≤ Restart.clock A β t 93 initial := by
  have size : (window 93).card ≤ 100000 := by
    rw [card_window (by decide)]
    decide +kernel
  have hc : M A β t 93 ≤ Restart.mark A β t 93 initial + 0.00001 :=
    broad_at h (by decide) (by decide) size fun _ hs => initial_loss hs
  have ht : total A β t 93 ≤ Restart.clock A β t 93 initial + 0.00001 := by
    rw [total,Restart.clock]
    linarith only [hc]
  linarith only [ht,initial_mass h]

#print axioms initial_mass
#print axioms transport
#print axioms start


variable {k : ℕ}
open Lower (cut cut_test outer_tail)

private theorem uniform_tail (hk : k ≤ K) (hK : K ≤ 400000000) (S : ℕ) :
    cut k (waitAvg (K-k) (edge K)) S ≤ waitAvg (K-k) (finalMark design K) S + 0.001 := by
  rw [cut]
  split
  · rename_i h
    let n := K-k
    have he : k+n = K := Nat.add_sub_of_le hk
    have hf := edge_test K
    have hg := final_test design K
    have hh := finishBy_test (2*n+120000)
    have hi (i : ℕ) : edge K (S+i) - finalMark design K (S+i) ≤
        1 - finishBy (2*n+120000) (0+i) := by
      have he' : 2 * (K+27190) = 2*k + 2*n + 54380 := by rw [← he]; ring
      simp only [edge,finalMark,design,clockWindow,finishBy,he']
      split_ifs <;> first | omega | norm_num
    refine sub_le_iff_le_add'.mp (le_trans ?_ (outer_tail n (by omega)))
    have hs' := Marked.geometric_total n
    change waitAvg n _ _ - waitAvg n _ _ ≤ _
    rw [waitAvg,waitAvg,waitAvg,← hs'.tsum_eq,
      ← (hf.summable n S).tsum_sub (hg.summable n S), ← hs'.summable.tsum_sub (hh.summable n 0)]
    refine ((hf.summable n S).sub (hg.summable n S)).tsum_le_tsum (fun w => ?_)
      (hs'.summable.sub (hh.summable n 0))
    simpa only [mul_sub,mul_one] using mul_le_mul_of_nonneg_left (hi w.val.valSum)
      (by positivity : 0 ≤ ((2:ℝ)^w.val.valSum)⁻¹)
  exact add_nonneg (((final_test design K).avg _ _).1) (by norm_num)

theorem clip (h : State A β t) (hl : 129 ≤ j) (hu : j ≤ 155)
    (hk : d (j+3) ≤ K) (hK : K ≤ 400000000) :
    Restart.clock A β t j (waitAvg (K - d (j+3)) (edge K)) ≤
    Restart.clock A β t j (waitAvg (K - d (j+3)) (finalMark design K)) +
      0.002 * total A β t 144 + 0.00002 := by
  have hf := (edge_test K).avg (K - d (j+3))
  have hg := (final_test design K).avg (K - d (j+3))
  have h₁ := Lower.trim_loss h hl hu hf
  have h₂ := Lower.uniform h hl hu (cut_test _ hf) hg (uniform_tail hk hK)
  linarith only [h₁,h₂,Lower.mass_bound h hl hu]

#print axioms uniform_tail
#print axioms clip


set_option exponentiation.threshold 390000

variable {N : ℕ} {ξ : ℝ}

theorem positive (h : State A β t) (hl : 144 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.00465 ≤ booked A β t j + pending design A β t j K := by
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
  have hs := transport h il iu hbase (by omega)
  have hz := clock_scaled h.laws.weighted (by decide : 93 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) (gain_le hmin)
    initial_test ((edge_test K).avg (K - 102753)) (gain hmin)
  have hb := clip h il iu hbase hmax
  have hm : 0 ≤ total A β t 144 := by linarith only [h.floor]
  have ht := (State.LaterPart.transport (c := design) h il hi hu hk hK).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Lower.Rates.later (by omega : 129 ≤ j) hu) hm))
  have hx := x_nonneg K
  have hg := mul_le_mul_of_nonneg_left (start h)
    (by linarith only [hx] : 0 ≤ 1 / 2 + 310 * x K)
  linarith only [hs,hz,hb,ht,hg,h.floor,gain_le hmin,mul_nonneg hx hm]

open Fourth.Book (stopped level_low level_high)

theorem both (hp : ForecastPower.Primitive) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^376458*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 15999 120 N t ∧ Heads 15999 N t := by
  have hA : Seed A := ⟨ξ,ha⟩
  let α := fun _ : BWord => (1 : ℝ)
  have hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1 := fun _ _ => ⟨zero_le_one,le_rfl⟩
  have h₁ := level_low ht hn
  have h₂ := level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  have hc : (15999 : ℝ) = design.E := by norm_num [design]
  obtain ⟨j,hj,a⟩ := JointClock.date_exists (c := design) (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 144 ≤ 252)
    (by rw [show d (144+3) = 943393 by decide +kernel]; push_cast; linarith only [h₁,hc])
  refine date_visit a (by omega) (by linarith only [h₂]) hA ha hxi hα ht
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 1200 ≤ 376458))).trans hn) ?_
  have hw := stopped_weighted hA hα N t
  have hm := stopped_decreasing hA hα N t
  have hs := stopped_seed hA (by linarith only [h₁] : 14607 ≤ crossingLevel N t) α
  exact positive ⟨hp,forecast_laws67 hp hA hw hm ht,h _ hw hm hs⟩ hj a.index a.low a.high

theorem visit (hp : ForecastPower.Primitive) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^376458*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 15999 120 N t := (both hp ha hxi ht hn hu h).1

#print axioms positive
#print axioms both
#print axioms visit

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward
end