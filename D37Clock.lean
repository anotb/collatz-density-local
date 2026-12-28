module

public import D37ClockSharp
public import D37ClockBooking
public import D37Restart67

/-! Transport of increasing marks from 103 through at most 142, then of arbitrary
    marks until the last partial block. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock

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
open Sharp
open Fourth.JointClock (Design finalMark final_test row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] Restart.family central Restart.total Restart.booked Restart.clock pending

structure State (A : Finset BWord) (β : BWord → ℝ) (t : ℕ) : Prop where
  prim : ForecastPower.Primitive
  laws : Restart.ForecastLaws A β t
  entry : Lower67 (total A β t)

variable {A : Finset BWord} {α β : BWord → ℝ} {j i t q K : ℕ} {F : ℕ → ℝ} {c : Design}

namespace State

theorem scaled (h : State A β t) :
    0.0318 ≤ total A β t 144 ∧
    ∀ j, 103 ≤ j → j < 144 → B A β t j ≤ 1.032 * total A β t 144 := by
  obtain ⟨v,hv,hm,hp⟩ := h.laws.early.scaled h.entry 144 (by decide) le_rfl
  have hv₀ := zero_le_one.trans hv
  refine ⟨?_, ?_⟩
  · rw [hm]
    have hy : 0.0318 ≤ ForecastPower.lower 144 := by
      have hy' : (31800000000 : ℝ) ≤ ForecastPower.y 144 := by exact_mod_cast Rates.scales.1
      rw [ForecastPower.lower]
      linarith only [hy']
    exact hy.trans (le_mul_of_one_le_right (by linarith only [hy]) hv)
  intro j hl hu
  have hb := h.laws.early.delay (j-3) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hb
  have hz : (125:ℝ) * ForecastPower.y (j-3) ≤ 129 * ForecastPower.y 144 := by
    exact_mod_cast Rates.scales.2.1 (j-3) (by omega) (by omega)
  rw [hm]
  refine hb.trans ((hp (j-3) (by omega) (by omega)).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hv₀
  unfold ForecastPower.lower
  linarith only [hz]

theorem floor (h : State A β t) : 0.0318 ≤ total A β t 144 := h.scaled.1

theorem parent (h : State A β t) (hl : 103 ≤ j) (hu : j < 253) :
    √(B A β t j) ≤ Rates.factor j / (100:ℝ) * total A β t 144 := by
  have h0 : 0 ≤ total A β t 144 := by linarith only [h.floor]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rcases lt_or_ge j 144 with hj | hj
  · rw [Rates.factor, ite_eq_left hj]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right h.floor h0
    linarith only [h.scaled.2 j hl hj, h0, h1]
  rw [Rates.factor, ite_eq_right (by omega)]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right h.floor h0
  have hs := (h.laws.scalar.later (h.laws.start h.entry) hj hu.le).2
  rw [Restart.ForecastLaws.delayed,ite_eq_left (by omega),ForecastSetup.extra] at hs
  rcases le_total 0 (0.046 - total A β t 144) with he | he
  · rw [max_eq_right he] at hs
    linarith only [hs,h.floor,h1]
  rw [max_eq_left he] at hs
  linarith only [hs,h0,h1]

private theorem variation (h : State A β t) (hl : 103 ≤ i) (hu : i ≤ 144) :
    total A β t i ≤ total A β t 103 +
      2 * (Smooth.Ledger.scalar i - Smooth.Ledger.scalar 103) * total A β t 144 := by
  induction i, hl using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hs := h.laws.early.step i (by omega) hu
    rw [ForecastPower.fixed_eq (Or.inr (by omega))] at hs
    have hn := ForecastPower.coeff_nonneg i
    have hp := h.parent hi (by omega)
    rw [Rates.factor,ite_eq_left (by omega)] at hp
    push_cast at hp
    have h0 : 0 ≤ total A β t 144 := by linarith only [h.floor]
    have hc := mul_le_mul_of_nonneg_right (Smooth.Ledger.scalar_debit (by omega : 101 ≤ i) hu) h0
    have hf := mul_le_mul_of_nonneg_right
      (by linarith only [h.floor] : 1 ≤ 32*total A β t 144) (forecastF_nonneg i)
    linarith only [ih (by omega), (le_abs_self _).trans hs, hc, hf,
      mul_le_mul_of_nonneg_left hp hn, mul_nonneg hn h0]

theorem initial_mass (h : State A β t) :
    0.962 * total A β t 144 ≤ total A β t 103 := by
  have he : Smooth.Ledger.scalar 144 - Smooth.Ledger.scalar 103 ≤ 0.019 := by
    have hr : (Smooth.Ledger.past 144:ℝ) ≤ Smooth.Ledger.past 103 + 19000000000 := by
      exact_mod_cast Rates.scales.2.2
    unfold Smooth.Ledger.scalar
    linarith only [hr]
  linarith only [h.variation (by decide : 103 ≤ 144) le_rfl,
    mul_le_mul_of_nonneg_right he (by linarith only [h.floor] : 0 ≤ total A β t 144)]

private theorem deletion (h : Restart.ForecastLaws A α t) (hl : 101 ≤ j) (hu : j < 253) :
    |Restart.clockDeletion A α t j| ≤ forecastF j := by
  rcases lt_or_ge j 144 with hj | hj
  · have hf : endpointCost j ≤ forecastF j :=
      (le_add_of_nonneg_left (by positivity)).trans (power_endpoint_le hl hj)
    have hd := (Restart.deletion_loss h.seed h.weighted h.positive
      (by omega : 25 ≤ j) (by omega : j < 256)).trans hf
    simpa only [look_zero (by omega : 30 ≤ j), law_zero, Restart.clockDeletion] using hd
  exact h.debit j hj hu

namespace MonotonePart
open Fourth.JointClock.Near (error_sum avg_mono)

private theorem comparison (hp : ForecastPower.Primitive) (h : Restart.ForecastLaws A α t)
    (hl : 101 ≤ j) (hu : j < 142) (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Restart.clock A α t (j+1) F +
      (Sharp.Ledger.slope j * √(B A α t j) + Smooth.Ledger.fixed j) := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A α t j (nextQ j) i x ∧
      hist A α t j (nextQ j) i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.weighted hj.le _ _ i x, hist_cap h.seed h.weighted h.positive hj le_rfl i x⟩
  obtain ⟨E,he,hbound⟩ := Sharp.Ledger.bands hp hl hu hf hm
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

private theorem step (h : State A α t) (hl : 103 ≤ j) (hu : j < 142)
    (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Restart.clock A α t (j+1) F +
      (Rates.charge Sharp.Ledger.coeff (j+1) - Rates.charge Sharp.Ledger.coeff j) * total A α t 144 := by
  have hr := Rates.relative Sharp.Ledger.coeff hl (by omega : j < 253) h.floor (h.parent hl (by omega))
  exact (comparison h.prim h.laws (by omega) hu hf hm).trans (add_le_add le_rfl hr)

private theorem compare (h : State A α t) (hl : 103 ≤ i) (hij : i ≤ j)
    (hu : j ≤ 142) (hk : d (j+3) ≤ K) (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t i (waitAvg (K - d (i+3)) F) ≤
      Restart.clock A α t j (waitAvg (K - d (j+3)) F) +
      (Rates.charge Sharp.Ledger.coeff j - Rates.charge Sharp.Ledger.coeff i) * total A α t 144 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ht := (grid (j := j) (by omega)).later
    rw [show j+1+3 = j+4 by omega] at hk ⊢
    have hp := ih (by omega) (ht.le.trans hk)
    rw [show K - d (j+3) = d (j+4) - d (j+3) + (K - d (j+4)) by omega, waitAvg_add hf] at hp
    have hs := step h (by omega : 103 ≤ j) (by omega) (hf.avg (K - d (j+4))) (avg_mono hf hm _)
    linarith only [hp,hs]

theorem transport (h : State A α t) (hl : 129 ≤ j) (hu : j ≤ 142)
    (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t 103 (waitAvg (d (j+3) - 152365) F) ≤
      Restart.clock A α t j F + 0.500 * total A α t 144 := by
  have hs := compare h (le_refl 103) (by omega : 103 ≤ j) hu le_rfl hf hm
  rw [Nat.sub_self,waitAvg_zero, Sharp.dates.2.1] at hs
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Rates.early hu) (by linarith only [h.floor])))

end MonotonePart

namespace LaterPart

private theorem pairing (h : State A β t) (hl : 129 ≤ j) (hu : j < 253)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (hf : ForecastTest F)
    {δ : ℝ} (hδ : |δ| ≤ forecastF j) :
    Restart.clock A β t j (waitAvg (q - curQ j) F) ≤
      booked A β t j + (∑ S ∈ window j, residueAvg q
        (fun x => hist A β t j q S x * suffixLaw q S F x)) - δ +
      (Rates.charge Half.Ledger.coeff (j+1) - Rates.charge Half.Ledger.coeff j) * total A β t 144 := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A β t j q i x ∧
      hist A β t j q i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.laws.weighted hj.le _ _ i x, hist_cap h.laws.seed h.laws.weighted
      h.laws.positive hj hqt i x⟩
  have hh := error_step (δ := δ) (r := Half.Ledger.fixed j)
    (f' := fun i => suffixLaw q i F) (b := 16 / 2 ^ 44)
    hq ha (fun i _ => Half.Ledger.bands h.prim (by omega) hu hq hqt i hf)
    (B_hist h.laws.seed β t hj.le q) rfl rfl (Half.Ledger.square (by omega) hu) (add_le_add le_rfl hδ)
  have ht := clock_proj h.laws.seed β t hj.le hq hf
  have hd := Rates.relative Half.Ledger.coeff (by omega : 103 ≤ j) hu h.floor (h.parent (by omega) hu)
  change Half.Ledger.slope j * √(B A β t j) + Half.Ledger.fixed j ≤ _ at hd
  linarith only [ht, (abs_le.mp hh).1,hd]

private theorem step (h : State A β t) (hl : 129 ≤ j) (hu : j < 253) (hf : ForecastTest F) :
    Restart.clock A β t j (waitAvg (d (j+4) - d (j+3)) F) ≤
      Restart.clock A β t (j+1) F +
      (Rates.charge Half.Ledger.coeff (j+1) - Rates.charge Half.Ledger.coeff j) * total A β t 144 := by
  have hj : j < 256 := by omega
  have hh := pairing h hl hu (cur_le_next hj) le_rfl hf (deletion h.laws (by omega) hu)
  have hn := clock_next_le h.laws.seed h.laws.weighted h.laws.decreasing t
    (by omega : 30 ≤ j) hj hf
  have h₁ : d j ≤ d (j+3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j+4) - d (j+3) by unfold nextQ curQ; omega] at hh
  unfold Restart.clockDeletion at hh
  linarith only [hh,hn]

theorem compare (h : State A β t) (hl : 129 ≤ i) (hij : i ≤ j)
    (hu : j < 253) (hk : d (j+3) ≤ K) (hf : ForecastTest F) :
    Restart.clock A β t i (waitAvg (K - d (i+3)) F) ≤
      Restart.clock A β t j (waitAvg (K - d (j+3)) F) +
      (Rates.charge Half.Ledger.coeff j - Rates.charge Half.Ledger.coeff i) * total A β t 144 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ht := (grid (j := j) (by omega)).later
    rw [show j+1+3 = j+4 by omega] at hk ⊢
    have hp := ih (by omega) (ht.le.trans hk)
    rw [show K - d (j+3) = d (j+4) - d (j+3) + (K - d (j+4)) by omega, waitAvg_add hf] at hp
    have hs := step h (by omega : 129 ≤ j) (by omega) (hf.avg (K - d (j+4)))
    linarith only [hp,hs]

theorem transport (h : State A β t) (hl : 129 ≤ i) (hij : i ≤ j)
    (hu : j < 253) (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    Restart.clock A β t i (waitAvg (K - d (i+3)) (finalMark c K)) ≤
      booked A β t j + pending c A β t j K +
      (Rates.charge Half.Ledger.coeff (j+1) - Rates.charge Half.Ledger.coeff i) * total A β t 144 := by
  have hq : curQ j ≤ K - d j := Nat.sub_le_sub_right hk _
  have hqt : K - d j ≤ nextQ j := Nat.sub_le_sub_right hK _
  have hp := pairing h (hl.trans hij) hu hq hqt (final_test c K) (δ := 0)
    (by simpa using forecastF_nonneg j)
  have h₁ : d j ≤ d (j+3) := d_le (by omega) (by omega)
  have ht := compare h hl hij hu hk (final_test c K)
  rw [show K - d j - curQ j = K - d (j+3) by unfold curQ; omega,
    hist_pair_sum h.laws.seed β t (by omega : j ≤ 256) (K - d j)
      (fun S => suffixLaw (K - d j) S (finalMark c K)),sub_zero] at hp
  simp only [pending,row,branch,mul_assoc] at hp ⊢
  linarith only [hp,ht]

theorem remaining (h : State A β t) (hij : 129 ≤ j)
    (hu : j < 253) (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    Restart.clock A β t (min j 142)
        (waitAvg (K - d (min j 142 + 3)) (finalMark c K)) ≤
      booked A β t j + pending c A β t j K + 0.062 * total A β t 144 := by
  have hh := transport (c := c) h (by omega : 129 ≤ min j 142) (min_le_left _ _) hu hk hK
  exact hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Rates.later hij hu) (by linarith only [h.floor])))

end LaterPart
end State

#print axioms State.scaled
#print axioms State.initial_mass
#print axioms State.MonotonePart.transport
#print axioms State.LaterPart.remaining

section Final

set_option exponentiation.threshold 210000
variable {N S : ℕ} {ξ : ℝ}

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
    0.962 * total A β t 144 - 0.00001 ≤ Restart.clock A β t 103 initial := by
  have size : (window 103).card ≤ 100000 := by
    rw [card_window (by decide)]
    decide +kernel
  have hc : M A β t 103 ≤ Restart.mark A β t 103 initial + 0.00001 :=
    broad_at h (by decide) (by decide) size fun _ hs => wide_loss hs
  have ht : total A β t 103 ≤ Restart.clock A β t 103 initial + 0.00001 := by
    rw [total,Restart.clock]
    linarith only [hc]
  linarith only [ht,h.initial_mass]

private theorem trim_row (h : State A α t) (hl : 129 ≤ j) (hu : j ≤ 142)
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

private theorem trim_loss (h : State A α t) (hl : 129 ≤ j) (hu : j ≤ 142) :
    Restart.clock A α t j (lower (d (j+3))) ≤
      Restart.clock A α t j (trimmed (d (j+3))) + 0.000013 := by
  have hc : ((window j).card : ℝ) ≤ 130000 := by
    rw [card_window (by omega)]
    exact_mod_cast (data hl hu).2.2.2.2
  have hd := sum_le_sum (fun S hS => trim_row h hl hu (S := S) hS)
  rw [sum_sub_distrib,← mark_hist h.laws.seed α t (by omega : j ≤ 256)
    (lower (d (j+3))),← mark_hist h.laws.seed α t (by omega : j ≤ 256)
    (trimmed (d (j+3))),sum_const,nsmul_eq_mul] at hd
  unfold Restart.clock
  linarith only [hd,hc]

theorem positive (h : State A β t) (hl : 129 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.00465 ≤ booked A β t j + pending design A β t j K := by
  let i := min j 142
  have il : 129 ≤ i := by unfold i; omega
  have iu : i ≤ 142 := min_le_right _ _
  have hi : i ≤ j := min_le_left _ _
  have hd := Sharp.data il iu
  have hs := State.MonotonePart.transport h il iu (lower_test (d (i+3))) (lower_mono _)
  have hz := clock_scaled h.laws.weighted (by decide : 103 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) (by norm_num : (0.974 : ℝ) ≤ 1)
    initial_test ((lower_test (d (i+3))).avg (d (i+3) - 152365))
    (Sharp.gain (K := d (i+3)) hd.1 hd.2.1)
  have hb := trim_loss h il iu
  have ht := State.LaterPart.remaining (c := design) h hl hu hk hK
  have hbase := (d_le (by omega : i+3 ≤ j+3) (by omega)).trans hk
  have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
    (Mid.final_date.trans_le (by decide)))
  have hg := clock_scaled h.laws.weighted (by omega : i ≤ 256)
    (booked_nonneg h.laws.decreasing t (by omega)) (by norm_num : (0.499 : ℝ) ≤ 1)
    (trim_test (d (i+3))) ((final_test design K).avg (K - d (i+3)))
    (Sharp.median (k := d (i+3)) (K := K) hbase hmax)
  change Restart.clock A β t i (waitAvg (K - d (i+3)) (finalMark design K)) ≤
    booked A β t j + pending design A β t j K + 0.062 * total A β t 144 at ht
  linarith only [hs,hz,hb,ht,hg,start h,h.floor]

def Entry (A : Finset BWord) (t : ℕ) : Prop :=
  ∀ β : BWord → ℝ, Weighted A β → Decreasing A β →
    (∀ u ∈ A, β u = 1) → Lower67 (total A β t)

theorem forecast (hp : ForecastPower.Primitive) (hA : Seed A) (ht : 1 ≤ t)
    (h : Entry A t) : Forecast design A t := by
  intro β hw hm he j K hl hu hk hK
  exact positive ⟨hp,forecast_laws67 hp hA hw hm ht,h β hw hm he⟩ hl hu hk hK

theorem visit (hp : ForecastPower.Primitive) (hA : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^196641*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 23399 120 N t :=
  (visit_of_forecast hA hxi ht hn hu (forecast hp ⟨ξ,hA⟩ ht h)).1

theorem visit25699 (hp : ForecastPower.Primitive) (hA : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^196641*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 25699 120 N t :=
  Wide.weaken (visit hp hA hxi ht hn hu h) (by decide)

theorem heads23399 (hp : ForecastPower.Primitive) (hA : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^196641*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Heads 23399 N t :=
  (visit_of_forecast hA hxi ht hn hu (forecast hp ⟨ξ,hA⟩ ht h)).2

theorem heads (hp : ForecastPower.Primitive) (hA : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^196641*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Heads 25699 N t := by
  obtain ⟨S,hs,hw,hm⟩ := heads23399 hp hA hxi ht hn hu h
  exact ⟨S,hs,fun p h => ⟨(hw p h).1,(hw p h).2.trans (by omega)⟩,hm⟩

#print axioms start
#print axioms positive
#print axioms visit
#print axioms heads23399
#print axioms heads

end Final
end CollatzLocal.Narrow.DensityRoute.Port.Clock
end
