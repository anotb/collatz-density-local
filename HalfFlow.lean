module

public import HalfLedger

/-!
# Transporting an arbitrary nonnegative time test

The same integer ledger covers the full comparisons and a final
comparison stopped at any intermediate precision. The zero test
and the terminal window both retain the entire booked mass.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Half

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option maxRecDepth 8192
attribute [local irreducible] family

structure State (A : Finset BWord) (β : BWord → ℝ) (t : ℕ) : Prop where
  laws : ForecastLaws A β t
  score : 5.02 ≤ total A β t 0 - forecastPenalty (B A β t)

variable {A : Finset BWord} {β : BWord → ℝ} {j i t q K : ℕ} {F : ℕ → ℝ}

namespace State

theorem floor (h : State A β t) : 0.064 ≤ total A β t 144 :=
  (Smooth.scale_bounds checked_profile h.laws h.score).1

theorem parent (h : State A β t) (hl : 125 ≤ j) (hu : j < 253) :
    B A β t j ≤ 1.2 * total A β t 144 := by
  rcases lt_or_ge j 144 with hj | hj
  · exact (Smooth.scale_bounds checked_profile h.laws h.score).2.2 j (by omega) (by omega)
  have hs := h.laws.start h.score
  have he : ForecastSetup.extra (total A β t) = 0 := by
    rw [ForecastSetup.extra, max_eq_left (by linarith only [h.floor])]
  rw [he,add_zero] at hs
  exact (h.laws.scalar.later hs hj hu.le).2

private theorem deletion (h : State A β t) (hl : 125 ≤ j) (hu : j < 253) :
    |clockDeletion A β t j| ≤ forecastF j := by
  rcases lt_or_ge j 144 with hj | hj
  · have hf : endpointCost j ≤ forecastF j :=
      (le_add_of_nonneg_left (by positivity)).trans (power_endpoint_le (by omega) hj)
    have hd := (deletion_loss h.laws.seed h.laws.weighted h.laws.positive
      (by omega : j < 256)).trans hf
    simpa only [look_zero (by omega : 30 ≤ j), law_zero, clockDeletion] using hd
  exact h.laws.debit j hj hu

private theorem pairing (h : State A β t) (hl : 125 ≤ j) (hu : j < 253)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (hf : ForecastTest F)
    {δ : ℝ} (hδ : |δ| ≤ forecastF j) :
    Active.clock A β t j (waitAvg (q - curQ j) F) ≤
      booked A β t j + (∑ S ∈ window j, residueAvg q
        (fun x => hist A β t j q S x * suffixLaw q S F x)) - δ +
      (Ledger.charge (j+1) - Ledger.charge j) * total A β t 144 := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A β t j q i x ∧
      hist A β t j q i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.laws.weighted hj.le _ _ i x, hist_cap h.laws.seed h.laws.weighted
      h.laws.positive hj hqt i x⟩
  have hh := error_step (δ := δ) (r := Ledger.fixed j)
    (f' := fun i => suffixLaw q i F) (b := 16 / 2 ^ 44)
    hq ha (fun i _ => Ledger.bands checked_profile.fifth hl hu hq hqt i hf)
    (B_hist h.laws.seed β t hj.le q) rfl rfl (Ledger.square hl hu) (add_le_add le_rfl hδ)
  have ht := clock_proj h.laws.seed β t hj.le hq hf
  have he : 0 ≤ Ledger.slope j := by unfold Ledger.slope; positivity
  have hr : 0 ≤ Ledger.fixed j := add_nonneg (by positivity) (forecastF_nonneg j)
  have hd := Smooth.relative (c := Ledger.charge (j+1) - Ledger.charge j)
    h.floor (h.parent hl hu) he hr (by linarith only [Ledger.debit hl hu])
  linarith only [ht, (abs_le.mp hh).1,hd]

private theorem step (h : State A β t) (hl : 125 ≤ j) (hu : j < 253) (hf : ForecastTest F) :
    Active.clock A β t j (waitAvg (d (j+4) - d (j+3)) F) ≤
      Active.clock A β t (j+1) F +
      (Ledger.charge (j+1) - Ledger.charge j) * total A β t 144 := by
  have hj : j < 256 := by omega
  have hh := h.pairing hl hu (cur_le_next hj) le_rfl hf (h.deletion hl hu)
  have hn := clock_next_le h.laws.seed h.laws.weighted h.laws.decreasing t
    (by omega : 30 ≤ j) hj hf
  have h₁ : d j ≤ d (j+3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j+4) - d (j+3) by unfold nextQ curQ; omega] at hh
  unfold clockDeletion at hh
  linarith only [hh,hn]

theorem compare (h : State A β t) (hl : 125 ≤ i) (hij : i ≤ j)
    (hu : j < 253) (hk : d (j+3) ≤ K) (hf : ForecastTest F) :
    Active.clock A β t i (waitAvg (K - d (i+3)) F) ≤
      Active.clock A β t j (waitAvg (K - d (j+3)) F) +
      (Ledger.charge j - Ledger.charge i) * total A β t 144 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ht := (grid (j := j) (by omega)).later
    rw [show j+1+3 = j+4 by omega] at hk ⊢
    have hp := ih (by omega) (ht.le.trans hk)
    rw [show K - d (j+3) = d (j+4) - d (j+3) + (K - d (j+4)) by omega, waitAvg_add hf] at hp
    have hs := h.step (by omega : 125 ≤ j) (by omega) (hf.avg (K - d (j+4)))
    linarith only [hp,hs]

private theorem charge_le (hl : 125 ≤ i) (hij : i ≤ j) (hu : j ≤ 253) :
    Ledger.charge i ≤ Ledger.charge j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have he : 0 ≤ Ledger.slope j := by unfold Ledger.slope; positivity
    have hf : 0 ≤ Ledger.fixed j := add_nonneg (by positivity) (forecastF_nonneg j)
    linarith only [ih (by omega),he,hf,Ledger.debit (by omega : 125 ≤ j) hu]

theorem transport (h : State A β t) (hl : 125 ≤ i) (hij : i ≤ j)
    (hu : j < 253) (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    Active.clock A β t i (waitAvg (K - d (i+3)) (Book.finalMark K)) ≤
      booked A β t j + Book.pending A β t j K +
      (Ledger.charge 253 - Ledger.charge i) * total A β t 144 := by
  have hq : curQ j ≤ K - d j := Nat.sub_le_sub_right hk _
  have hqt : K - d j ≤ nextQ j := Nat.sub_le_sub_right hK _
  have hp := h.pairing (hl.trans hij) hu hq hqt (Book.final_test K) (δ := 0)
    (by simpa using forecastF_nonneg j)
  have h₁ : d j ≤ d (j+3) := d_le (by omega) (by omega)
  have ht := h.compare hl hij hu hk (Book.final_test K)
  rw [show K - d j - curQ j = K - d (j+3) by unfold curQ; omega,
    hist_pair_sum h.laws.seed β t (by omega : j ≤ 256) (K - d j)
      (fun S => suffixLaw (K - d j) S (Book.finalMark K)),sub_zero] at hp
  have hc := mul_le_mul_of_nonneg_right
    (charge_le (by omega : 125 ≤ j+1) hu (by decide))
    (by linarith only [h.floor] : 0 ≤ total A β t 144)
  simp only [Book.pending,Book.row,branch,mul_assoc] at hp ⊢
  linarith only [hp,ht,hc]

#print axioms floor
#print axioms compare
#print axioms transport

end State
end CollatzLocal.Narrow.Fourth.Half
end
