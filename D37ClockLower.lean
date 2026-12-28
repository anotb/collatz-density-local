module

public import D37ClockLowerLedger
import all D37Clock
import all D37ClockSharp
import all Level.Five.GateNarrowForecastProj

/-! Charge the affine early comparison against the stage 144 population.
After the switch use the existing arbitrary-test estimates. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Lower.Rates

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Fourth Active
open Ledger (intercept tilt)
open Sharp.Rates (excess)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def factor (j : ℕ) : ℕ := if j < 144 then 573 else 740

def base (j : ℕ) := factor j * intercept j + 3200 * (ForecastLedger.f j + excess j)
def linear (j : ℕ) := factor j * tilt j
def cumulative (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if j < 101 then 0 else cumulative p j + p j

noncomputable def charge (K j : ℕ) :=
  ((cumulative base j : ℝ) + cumulative linear j * x K) / 100000000000000

theorem costs : cumulative base 155 ≤ 30100000000000 ∧
    cumulative linear 155 ≤ 18000000000000000 := by decide +kernel

theorem scales : (∀ i < 144, 98 ≤ i → 100 * ForecastPower.y i ≤ 104 * ForecastPower.y 144) ∧
    Smooth.Ledger.past 144 ≤ Smooth.Ledger.past 101 + 22500000000 := by decide +kernel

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
    charge K j - charge K 101 ≤ 0.301 + 180 * x K := by
  have h : (cumulative base j : ℝ) ≤ 30100000000000 := by
    exact_mod_cast (increasing base hu).trans costs.1
  have h' : (cumulative linear j : ℝ) ≤ 18000000000000000 := by
    exact_mod_cast (increasing linear hu).trans costs.2
  unfold charge
  rw [show cumulative base 101 = 0 by decide +kernel,show cumulative linear 101 = 0 by decide +kernel,
    Nat.cast_zero]
  linarith only [h,mul_le_mul_of_nonneg_right h' (x_nonneg K)]

section
open Sharp.Rates (step)

theorem later_costs :
    Sharp.Rates.cumulative Half.Ledger.coeff 253 ≤
      Sharp.Rates.cumulative Half.Ledger.coeff 155 + 1800000000000 ∧
    ∀ j < 155, 129 ≤ j → step Half.Ledger.coeff j ≤ 1800000000000 := by decide +kernel

theorem later {j : ℕ} (hl : 129 ≤ j) (hu : j < 253) :
    Sharp.Rates.charge Half.Ledger.coeff (j+1) - Sharp.Rates.charge Half.Ledger.coeff (min j 155) ≤ 0.018 := by
  rcases lt_or_ge j 155 with hj | hj
  · have h : (step Half.Ledger.coeff j : ℝ) ≤ 1800000000000 := by
      exact_mod_cast later_costs.2 j hj hl
    rw [min_eq_left hj.le,Sharp.Rates.charge,Sharp.Rates.charge,Sharp.Rates.cumulative,ite_eq_right (by omega),Nat.cast_add]
    linarith only [h]
  rw [min_eq_right hj]
  have h : (Sharp.Rates.cumulative Half.Ledger.coeff 253 : ℝ) ≤
      Sharp.Rates.cumulative Half.Ledger.coeff 155 + 1800000000000 := by exact_mod_cast later_costs.1
  have h' := Sharp.Rates.increasing Half.Ledger.coeff (show j+1 ≤ 253 by omega)
  unfold Sharp.Rates.charge at h' ⊢
  linarith only [h,h']

end

variable {j : ℕ} {m b : ℝ}

theorem debit (K : ℕ) (hl : 101 ≤ j) (hu : j < 155) :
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

theorem relative (K : ℕ) (hl : 101 ≤ j) (hu : j < 155) (hm : 0.0318 ≤ m)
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
#print axioms later
#print axioms relative

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Lower.Rates
end

/-! A single backward test from the requested date. All 54 early
transfers act on that test with the same affine parameter. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Lower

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

private theorem early_total (h : State A β t) (hl : 98 ≤ j) (hu : j < 144) :
    total A β t j ≤ 1.04 * total A β t 144 := by
  obtain ⟨v,hv,hm,hp⟩ := h.laws.early.scaled h.entry 144 (by decide) le_rfl
  have hz : (100:ℝ) * ForecastPower.y j ≤ 104 * ForecastPower.y 144 := by
    exact_mod_cast Rates.scales.1 j hu hl
  refine (hp j (by omega) (by omega)).trans ?_
  rw [hm,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hv)
  unfold ForecastPower.lower
  linarith only [hz]

theorem mass_bound (h : State A β t) (hl : 129 ≤ j) (hu : j ≤ 155) :
    M A β t j ≤ 2 * total A β t 144 := by
  have h₀ : 0 ≤ total A β t 144 := by linarith only [h.floor]
  refine (M_le_total h.laws.decreasing t (by omega)).trans ?_
  rcases lt_or_ge j 144 with hj | hj
  · linarith only [early_total h (by omega) hj,h₀]
  have hs := (h.laws.scalar.later (h.laws.start h.entry) hj (by omega)).1
  have ht := (h.laws.start h.entry).floor
  have hv := mul_le_mul_of_nonneg_right (ClockGrid.spent_le hj (by omega)) (le_trans (by norm_num) ht)
  unfold ForecastSetup.extra at hs hv
  rcases le_total 0 (0.046 - total A β t 144) with he | he
  · rw [max_eq_right he] at hs hv
    linarith only [hs,hv,h.floor]
  rw [max_eq_left he] at hs hv
  linarith only [hs,hv,h₀]

private theorem parent (h : State A β t) (hl : 101 ≤ j) (hu : j < 155) :
    √(B A β t j) ≤ Rates.factor j / (100:ℝ) * total A β t 144 := by
  rcases lt_or_ge j 144 with hj | hj
  · rw [Rates.factor, ite_eq_left hj]
    push_cast
    have h₀ : 0 ≤ total A β t 144 := by linarith only [h.floor]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hb := h.laws.early.delay (j-3) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hb
    linarith only [hb,early_total h (by omega : 98 ≤ j-3) (by omega),h₀,
      mul_le_mul_of_nonneg_right h.floor h₀]
  rw [Rates.factor,ite_eq_right (by omega)]
  have h' := h.parent (by omega : 103 ≤ j) (by omega)
  rwa [Sharp.Rates.factor,ite_eq_right (by omega)] at h'

private theorem variation (h : State A β t) (hl : 101 ≤ i) (hu : i ≤ 144) :
    total A β t i ≤ total A β t 101 +
      2 * (Smooth.Ledger.scalar i - Smooth.Ledger.scalar 101) * total A β t 144 := by
  induction i, hl using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hs := h.laws.early.step i (by omega) hu
    rw [ForecastPower.fixed_eq (Or.inr (by omega))] at hs
    have hn := ForecastPower.coeff_nonneg i
    have hp := parent h hi (by omega)
    rw [Rates.factor,ite_eq_left (by omega)] at hp
    push_cast at hp
    have h0 : 0 ≤ total A β t 144 := by linarith only [h.floor]
    have hc := mul_le_mul_of_nonneg_right (Smooth.Ledger.scalar_debit (by omega : 101 ≤ i) hu) h0
    have hf := mul_le_mul_of_nonneg_right
      (by linarith only [h.floor] : 1 ≤ 32*total A β t 144) (forecastF_nonneg i)
    linarith only [ih (by omega), (le_abs_self _).trans hs, hc, hf,
      mul_le_mul_of_nonneg_left hp hn, mul_nonneg hn h0]

theorem initial_mass (h : State A β t) :
    0.955 * total A β t 144 ≤ total A β t 101 := by
  have he : Smooth.Ledger.scalar 144 - Smooth.Ledger.scalar 101 ≤ 0.0225 := by
    have hr : (Smooth.Ledger.past 144:ℝ) ≤ Smooth.Ledger.past 101 + 22500000000 := by
      exact_mod_cast Rates.scales.2
    unfold Smooth.Ledger.scalar
    linarith only [hr]
  linarith only [variation h (by decide : 101 ≤ 144) le_rfl,
    mul_le_mul_of_nonneg_right he (by linarith only [h.floor] : 0 ≤ total A β t 144)]

private theorem comparison (hp : ForecastPower.Primitive) (h : Restart.ForecastLaws A α t)
    (hl : 101 ≤ j) (hu : j < 155) (hK : 140789 < K)
    (hF : F = waitAvg (K-d (j+4)) (edge K)) (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Restart.clock A α t (j+1) F +
      (Ledger.slope K j * √(B A α t j) + Smooth.Ledger.fixed j) := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A α t j (nextQ j) i x ∧
      hist A α t j (nextQ j) i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.weighted hj.le _ _ i x, hist_cap h.seed h.weighted h.positive hj le_rfl i x⟩
  have hJ : 140789 ≤ d (j+4) := by rw [← dates.2.1]; exact d_le (by omega) (by omega)
  obtain ⟨E,he,hbound⟩ := Ledger.bands hp hl hu hK hJ hF hf hm
  have hh := error_sum (E := E) (δ := Restart.clockDeletion A α t j) (r := Smooth.Ledger.fixed j)
    (f' := fun i => suffixLaw (nextQ j) i F) (b := 16 / 2 ^ 44)
    (cur_le_next hj) ha (fun i _ => he i)
    (B_hist h.seed α t hj.le (nextQ j)) rfl rfl hbound
    (add_le_add le_rfl (State.deletion h hl (by omega)))
  have hn := clock_next_le h.seed h.weighted h.decreasing t (by omega : 30 ≤ j) hj hf
  have ht := clock_proj h.seed α t hj.le (cur_le_next hj) hf
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j + 4) - d (j + 3) by unfold nextQ curQ; omega] at ht
  unfold Restart.clockDeletion at hh
  linarith only [ht, hn, (abs_le.mp hh).1]

private theorem step (h : State A α t) (hl : 101 ≤ j) (hu : j < 155)
    (hK : 140789 < K)
    (hF : F = waitAvg (K-d (j+4)) (edge K)) (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Restart.clock A α t (j+1) F +
      (Rates.charge K (j+1) - Rates.charge K j) * total A α t 144 := by
  have hr := Rates.relative K hl hu h.floor (parent h hl hu)
  exact (comparison h.prim h.laws (by omega) hu hK hF hf hm).trans (add_le_add le_rfl hr)

private theorem compare (h : State A α t) (hl : 101 ≤ i) (hij : i ≤ j)
    (hu : j ≤ 155) (hk : d (j+3) ≤ K) (hK : 140789 < K) :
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
    have hs := step h (by omega : 101 ≤ j) (by omega) hK rfl
      ((edge_test K).avg (K - d (j+4))) (avg_mono (edge_test K) (edge_mono K) _)
    linarith only [hp,hs]

theorem transport (h : State A α t) (hl : 129 ≤ j) (hu : j ≤ 155)
    (hk : d (j+3) ≤ K) (hK : 140789 < K) :
    Restart.clock A α t 101 (waitAvg (K - 140789) (edge K)) ≤
      Restart.clock A α t j (waitAvg (K - d (j+3)) (edge K)) +
      (0.301 + 180 * x K) * total A α t 144 := by
  have hs := compare h (le_refl 101) (by omega : 101 ≤ j) hu hk hK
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
    0.955 * total A β t 144 - 0.00001 ≤ Restart.clock A β t 101 initial := by
  have size : (window 101).card ≤ 100000 := by
    rw [card_window (by decide)]
    decide +kernel
  have hc : M A β t 101 ≤ Restart.mark A β t 101 initial + 0.00001 :=
    broad_at h (by decide) (by decide) size fun _ hs => initial_loss hs
  have ht : total A β t 101 ≤ Restart.clock A β t 101 initial + 0.00001 := by
    rw [total,Restart.clock]
    linarith only [hc]
  linarith only [ht,initial_mass h]

#print axioms mass_bound
#print axioms transport
#print axioms start


variable {k S : ℕ} {G : ℕ → ℝ}

noncomputable def cut (k : ℕ) (F : ℕ → ℝ) (S : ℕ) : ℝ :=
  if S ≤ 2*k + 100000 then F S else 0

theorem cut_test (k : ℕ) (hf : ForecastTest F) : ForecastTest (cut k F) := by
  intro S
  rw [cut]
  split
  · exact hf S
  exact ⟨le_rfl,zero_le_one⟩

theorem dates_high (hl : 129 ≤ j) (hu : j ≤ 155) :
    465529 ≤ d (j+3) ∧ curQ j ≤ 324740 ∧
      hi j ≤ 90000 ∧ lo j + hi j + 1 ≤ 200000 := by
  interval_cases j <;> decide +kernel

private theorem gap (hl : 129 ≤ j) (hu : j ≤ 155) (hf : ForecastTest F) (hs : S ∈ window j) :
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

private theorem trim_row (h : State A α t) (hl : 129 ≤ j) (hu : j ≤ 155) (hf : ForecastTest F)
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

private theorem trim_loss (h : State A α t) (hl : 129 ≤ j) (hu : j ≤ 155) (hf : ForecastTest F) :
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

private theorem outer_tail (n : ℕ) (hn : n ≤ 400000000) :
    1 - waitAvg n (finishBy (2*n+120000)) 0 ≤ 0.001 := by
  have hu : (n : ℝ) ≤ 400000000 := by exact_mod_cast hn
  refine (waitAvg_too_late (x := 60000) (by omega) (by norm_num)
    (by push_cast; linarith)).trans ((exp_le_pow 8 ?_).trans (by norm_num))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < 2*n+120000))]
  push_cast
  linarith only [hu]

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
      have he' : 2 * (K+25190) = 2*k + 2*n + 50380 := by rw [← he]; ring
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

private theorem pointwise (hf : ForecastTest F) (hg : ForecastTest G)
    (hs : ∀ S, F S ≤ G S + 0.001) (q S : ℕ) (a : ResidueGroup q) :
    suffixLaw q S F a ≤ suffixLaw q S G a + 0.001 * refDensity q a := by
  have ht : ForecastTest (fun _ => 1) := fun _ => ⟨zero_le_one,le_rfl⟩
  have h₁ := Active.atom_summable hg q S a
  have h₂ := (Active.atom_summable ht q S a).mul_left 0.001
  rw [← suffixLaw_one q S,suffixLaw,suffixLaw,suffixLaw,mul_left_comm (0.001:ℝ),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_mul_left]
  refine ((Active.atom_summable hf q S a).tsum_le_tsum (fun w => ?_) (h₁.add h₂)).trans_eq
    (h₁.tsum_add h₂)
  simp only [Active.atom,mul_one]
  rw [mul_comm (0.001:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (hs _) (by split <;> positivity)

private theorem uniform (h : State A β t) (hl : 129 ≤ j) (hu : j ≤ 155)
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

theorem clip (h : State A β t) (hl : 129 ≤ j) (hu : j ≤ 155)
    (hk : d (j+3) ≤ K) (hK : K ≤ 400000000) :
    Restart.clock A β t j (waitAvg (K - d (j+3)) (edge K)) ≤
    Restart.clock A β t j (waitAvg (K - d (j+3)) (finalMark design K)) +
      0.002 * total A β t 144 + 0.00002 := by
  have hf := (edge_test K).avg (K - d (j+3))
  have hg := (final_test design K).avg (K - d (j+3))
  have h₁ := trim_loss h hl hu hf
  have h₂ := uniform h hl hu (cut_test _ hf) hg (uniform_tail hk hK)
  linarith only [h₁,h₂,mass_bound h hl hu]

#print axioms dates_high
#print axioms pointwise
#print axioms uniform_tail
#print axioms clip


set_option exponentiation.threshold 210000

variable {N : ℕ} {ξ : ℝ}

theorem positive (h : State A β t) (hl : 129 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.00465 ≤ booked A β t j + pending design A β t j K := by
  let i := min j 155
  have il : 129 ≤ i := by unfold i; omega
  have iu : i ≤ 155 := min_le_right _ _
  have hi : i ≤ j := min_le_left _ _
  have hbase := (d_le (by omega : i+3 ≤ j+3) (by omega)).trans hk
  have hmin := (dates_high il iu).1.trans hbase
  have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
    (Mid.final_date.trans_le (by decide)))
  have hs := transport h il iu hbase (by omega)
  have hz := clock_scaled h.laws.weighted (by decide : 101 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) (gain_le hmin)
    initial_test ((edge_test K).avg (K - 140789)) (gain hmin)
  have hb := clip h il iu hbase hmax
  have hm : 0 ≤ total A β t 144 := by linarith only [h.floor]
  have ht := (State.LaterPart.transport (c := design) h il hi hu hk hK).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Rates.later hl hu) hm))
  have hx := x_nonneg K
  have hg := mul_le_mul_of_nonneg_left (start h)
    (by linarith only [hx] : 0 ≤ 1 / 2 + 189 * x K)
  linarith only [hs,hz,hb,ht,hg,h.floor,gain_le hmin,mul_nonneg hx hm]

theorem forecast (hp : ForecastPower.Primitive) (hA : Seed A) (ht : 1 ≤ t)
    (h : Entry A t) : Forecast design A t := by
  intro β hw hm he j K hl hu hk hK
  exact positive ⟨hp,forecast_laws67 hp hA hw hm ht,h β hw hm he⟩ hl hu hk hK

theorem visit (hp : ForecastPower.Primitive) (hA : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^196641*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 19999 120 N t :=
  (visit_of_forecast hA hxi ht hn hu (forecast hp ⟨ξ,hA⟩ ht h)).1

#print axioms positive
#print axioms forecast
#print axioms visit

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Lower
end