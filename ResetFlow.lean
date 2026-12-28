module

public import ResetScale
public import FourthReset

/-!
# Propagation of the shifted clock test

Use the smoothed Fourier estimate through generation 185. The remaining
part of the existing clock comparison costs less than 0.002 of the
reference mass. At the final count the shifted test is a finite sum
over integral words.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Smooth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option maxRecDepth 8192
attribute [local irreducible] family central strip

variable {j t : ℕ} {A : Finset BWord} {α : BWord → ℝ}

theorem target_step (hj : j < 246) :
    target j = waitAvg (d (j+4) - d (j+3)) (target (j+1)) := by
  have hd := (d_le (i := j+4) (j := 249) (by omega) (by decide)).trans_eq
    initial_dates.2.2.2.2.2
  have hm := (grid (j := j) (by omega)).later
  unfold target
  rw [← waitAvg_add (clockWindow_test _)]
  rw [show j+1+3 = j+4 by omega, show d (j+4)-d (j+3)+(249848476-d (j+4)) =
    249848476-d (j+3) by omega]

private theorem deletion (h : ForecastLaws A α t) (hl : 101 ≤ j) (hu : j < 185) :
    |clockDeletion A α t j| ≤ forecastF j := by
  have hf : endpointCost j ≤ forecastF j := by
    rcases lt_or_ge j 144 with hj | hj
    · exact (le_add_of_nonneg_left (by positivity)).trans (power_endpoint_le hl hj)
    exact endpointCost_le hj (by omega)
  have hd := (deletion_loss h.seed h.weighted h.positive (by omega : j < 256)).trans hf
  simpa only [look_zero (by omega : 30 ≤ j), law_zero, clockDeletion] using hd

private theorem comparison (hp : ForecastPower.Primitive) (h : ForecastLaws A α t)
    (hl : 101 ≤ j) (hu : j < 185) :
    Active.clock A α t j (target j) ≤ Active.clock A α t (j+1) (target (j+1)) +
      (Ledger.slope j * √(B A α t j) + Ledger.fixed j) := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A α t j (nextQ j) i x ∧
      hist A α t j (nextQ j) i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.weighted hj.le _ _ i x, hist_cap h.seed h.weighted h.positive hj le_rfl i x⟩
  have hh := error_step (δ := clockDeletion A α t j) (r := Ledger.fixed j)
    (f' := fun i => suffixLaw (nextQ j) i (target (j+1))) (b := 16 / 2 ^ 44)
    (cur_le_next hj) ha (fun i _ => Ledger.bands hp hl hu i)
    (B_hist h.seed α t hj.le (nextQ j)) rfl rfl (Ledger.square hl hu)
    (add_le_add le_rfl (deletion h hl hu))
  have htest := target_test (j+1)
  have hn := clock_next_le h.seed h.weighted h.decreasing t (by omega : 30 ≤ j) hj htest
  have ht := clock_proj h.seed α t hj.le (cur_le_next hj) htest
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j + 4) - d (j + 3) by unfold nextQ curQ; omega,
    ← target_step (by omega : j < 246)] at ht
  unfold clockDeletion at hh
  linarith only [ht, hn, (abs_le.mp hh).1]

private theorem first_leg (hp : ForecastPower.Primitive) (h : ForecastLaws A α t)
    (hm : 0.064 ≤ total A α t 144)
    (hb : ∀ i, 101 ≤ i → i < 185 → B A α t i ≤ 1.2 * total A α t 144) :
    Active.clock A α t 101 (target 101) ≤ Active.clock A α t 185 (target 185) + 0.12 * total A α t 144 := by
  have aux (j : ℕ) (hl : 101 ≤ j) (hu : j ≤ 185) :
      Active.clock A α t 101 (target 101) ≤ Active.clock A α t j (target j) +
        Ledger.charge j * total A α t 144 := by
    induction j, hl using Nat.le_induction with
    | base => rw [Ledger.charge,Ledger.endpoints.1,Nat.cast_zero,zero_div,zero_mul,add_zero]
    | succ i hi ih =>
      have he : 0 ≤ Ledger.slope i := by unfold Ledger.slope; positivity
      have hf : 0 ≤ Ledger.fixed i := add_nonneg (by positivity) (forecastF_nonneg i)
      have hr := relative (c := Ledger.charge (i+1) - Ledger.charge i) hm (hb i hi hu)
        he hf (by linarith only [Ledger.debit hi hu])
      linarith only [ih (by omega), comparison hp h hi hu, hr]
  have hc : Ledger.charge 185 ≤ 0.12 := by
    have h₁ : (Ledger.cost 185 : ℝ) ≤ 120000000000 := by exact_mod_cast Ledger.endpoints.2.1
    unfold Ledger.charge
    linarith only [h₁]
  exact (aux 185 (by decide) le_rfl).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc (by linarith only [hm])))

private theorem last_leg (h : ForecastLaws A α t)
    (hs : 5.02 ≤ total A α t 0 - forecastPenalty (B A α t))
    (hm : 0.064 ≤ total A α t 144) :
    Active.clock A α t 185 (target 185) ≤ Active.clock A α t 246 (clockWindow 249882688) +
      0.002 * total A α t 144 := by
  have he : ForecastSetup.extra (total A α t) = 0 := by
    rw [ForecastSetup.extra, max_eq_left (by linarith only [hm])]
  have aux (j : ℕ) (hl : 185 ≤ j) (hu : j ≤ 246) :
      Active.clock A α t 185 (target 185) ≤ Active.clock A α t j (target j) +
        (ClockGrid.spent j - ClockGrid.spent 185) * total A α t 144 := by
    induction j, hl using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have hc := (h.controls hs).step i (by omega) (by omega) _ (target_test (i+1))
      simp only [ForecastSetup.credited, he, mul_zero, add_zero, ← target_step (by omega : i < 246),
        forecastClockCost] at hc
      linarith only [ih (by omega), hc]
  have h₀ := aux 246 (by decide) le_rfl
  have hz : target 246 = clockWindow 249882688 := by
    rw [target, show d (246+3) = 249848476 from initial_dates.2.2.2.2.2, Nat.sub_self, waitAvg_zero]
  rw [hz] at h₀
  exact h₀.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right Ledger.tail_cost (by linarith only [hm])))

theorem mark (hp : Relax.Profile) (h : ForecastLaws A α t)
    (hs : 5.02 ≤ total A α t 0 - forecastPenalty (B A α t)) :
    0.0035 ≤ Active.clock A α t 246 (clockWindow 249882688) := by
  obtain ⟨hm,h₀,hb⟩ := scale_bounds hp h hs
  linarith only [hm, h₀, initial h, first_leg hp.fifth h hm hb, last_leg h hs hm]

theorem strip_mass (hp : Relax.Profile) (h : ForecastLaws A α t) (hi : Inherited A α)
    (hs : 5.02 ≤ total A α t 0 - forecastPenalty (B A α t)) : StripMass t (family A 246) := by
  have hl := mark hp h hs
  have hq : curQ 246 = 38539885 := by decide +kernel
  have hpos : 0 < curQ 246 := by rw [hq]; decide
  rw [Active.clock, booked_zero hi t (by decide), add_zero, mark_window hpos, hq] at hl
  change 0.003 ≤ Active.scale * _
  rw [mul_sum]
  refine (by norm_num : (0.003 : ℝ) ≤ 0.0035).trans (hl.trans
    (sum_le_sum (s := family A 246) fun u hu => ?_))
  rw [strip]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right Active.scale_pos.le (h.weighted 246 (by decide) u hu).2)
    (sum_nonneg fun _ _ => rawTerm_nonneg _ _)

#print axioms first_leg
#print axioms mark
#print axioms strip_mass

end CollatzLocal.Narrow.Fourth.Smooth
end

