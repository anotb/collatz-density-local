module

public import NearError
public import NearLedger
import all ResetFlow

/-!
# Transporting a monotone test from generation 101

A suffix mark may vary with the chosen final time. Monotonicity
alone suffices for all 28 comparisons below.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock.Near

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active
open Half (State)
set_option maxRecDepth 8192
attribute [local irreducible] family central total

variable {i j K t : ℕ} {A : Finset BWord} {α : BWord → ℝ} {F : ℕ → ℝ}

private theorem comparison (hp : ForecastPower.Primitive) (h : ForecastLaws A α t)
    (hl : 101 ≤ j) (hu : j < 129) (hf : ForecastTest F) (hm : Monotone F) :
    Active.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Active.clock A α t (j+1) F +
      (Ledger.slope j * √(B A α t j) + Smooth.Ledger.fixed j) := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A α t j (nextQ j) i x ∧
      hist A α t j (nextQ j) i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.weighted hj.le _ _ i x, hist_cap h.seed h.weighted h.positive hj le_rfl i x⟩
  obtain ⟨E,he,hbound⟩ := Ledger.bands hp hl hu hf hm
  have hh := error_sum (E := E) (δ := clockDeletion A α t j) (r := Smooth.Ledger.fixed j)
    (f' := fun i => suffixLaw (nextQ j) i F) (b := 16 / 2 ^ 44)
    (cur_le_next hj) ha (fun i _ => he i)
    (B_hist h.seed α t hj.le (nextQ j)) rfl rfl hbound
    (add_le_add le_rfl (Smooth.deletion h hl (by omega)))
  have hn := clock_next_le h.seed h.weighted h.decreasing t (by omega : 30 ≤ j) hj hf
  have ht := clock_proj h.seed α t hj.le (cur_le_next hj) hf
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j + 4) - d (j + 3) by unfold nextQ curQ; omega] at ht
  unfold clockDeletion at hh
  linarith only [ht, hn, (abs_le.mp hh).1]

private theorem step (h : State A α t) (hl : 101 ≤ j) (hu : j < 129)
    (hf : ForecastTest F) (hm : Monotone F) :
    Active.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Active.clock A α t (j+1) F +
      (Ledger.charge (j+1) - Ledger.charge j) * total A α t 144 := by
  have hb := (Smooth.scale_bounds checked_profile h.laws h.score).2.2 j hl (by omega)
  have he : 0 ≤ Ledger.slope j := by unfold Ledger.slope; positivity
  have hg : 0 ≤ Smooth.Ledger.fixed j := add_nonneg (by positivity) (forecastF_nonneg j)
  have hr := Smooth.relative (c := Ledger.charge (j+1) - Ledger.charge j)
    h.floor hb he hg (by linarith only [Ledger.debit hl hu])
  exact (comparison checked_profile.fifth h.laws hl hu hf hm).trans (add_le_add le_rfl hr)

private theorem compare (h : State A α t) (hl : 101 ≤ i) (hij : i ≤ j)
    (hu : j ≤ 129) (hk : d (j+3) ≤ K) (hf : ForecastTest F) (hm : Monotone F) :
    Active.clock A α t i (waitAvg (K - d (i+3)) F) ≤
      Active.clock A α t j (waitAvg (K - d (j+3)) F) +
      (Ledger.charge j - Ledger.charge i) * total A α t 144 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ht := (grid (j := j) (by omega)).later
    rw [show j+1+3 = j+4 by omega] at hk ⊢
    have hp := ih (by omega) (ht.le.trans hk)
    rw [show K - d (j+3) = d (j+4) - d (j+3) + (K - d (j+4)) by omega, waitAvg_add hf] at hp
    have hs := step h (by omega : 101 ≤ j) (by omega) (hf.avg (K - d (j+4))) (avg_mono hf hm _)
    linarith only [hp,hs]

private theorem spent (hl : 101 ≤ j) (hu : j ≤ 129) :
    Ledger.charge j - Ledger.charge 101 ≤ 0.448 := by
  have aux (k : ℕ) (lo : j ≤ k) (hi : k ≤ 129) : Ledger.charge j ≤ Ledger.charge k := by
    induction k, lo using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi' ih =>
      have he : 0 ≤ Ledger.slope i := by unfold Ledger.slope; positivity
      have hg : 0 ≤ Smooth.Ledger.fixed i := add_nonneg (by positivity) (forecastF_nonneg i)
      linarith only [ih (by omega), Ledger.debit (hl.trans hi') hi, he, hg]
  have he : (Ledger.cost 129 : ℝ) ≤ 448000000000 := by exact_mod_cast Ledger.endpoints.2
  have hc := aux 129 hu le_rfl
  unfold Ledger.charge at hc ⊢
  rw [Ledger.endpoints.1,Nat.cast_zero]
  linarith only [hc,he]

theorem transport (h : State A α t) (hl : 101 ≤ j) (hu : j ≤ 129)
    (hf : ForecastTest F) (hm : Monotone F) :
    Active.clock A α t 101 (waitAvg (d (j+3) - 140789) F) ≤
      Active.clock A α t j F + 0.448 * total A α t 144 := by
  have hs := compare h (le_refl 101) hl hu le_rfl hf hm
  rw [show d (101+3) = 140789 from Smooth.initial_dates.2.2.2.2.1, Nat.sub_self, waitAvg_zero] at hs
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (spent hl hu) (by linarith only [h.floor])))

#print axioms transport

end CollatzLocal.Narrow.Fourth.JointClock.Near
end
