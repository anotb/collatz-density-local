module

public import ClockFees
import all HalfFlow
import all ResetFlow
import all Level.Five.GateNarrowRelaxFinish

/-!
# Transport from generation 119

The preceding six comparisons cost at most 0.193 of the reference
mass. The remaining comparisons, including a partial last one, cost
at most 0.216 of the same mass.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active
open Half (State)

set_option maxRecDepth 8192
attribute [local irreducible] family
variable {A : Finset BWord} {β : BWord → ℝ} {j i t q K : ℕ} {F : ℕ → ℝ} {c : Design}
variable {T b : ℕ → ℝ}

private theorem earlier (h : Relax.Scalar.Input T b) (hm : 0.064 ≤ T 144)
    (hb : ∀ i, 101 ≤ i → i < 144 → b i ≤ 1.2 * T 144) : 0.975 * T 144 ≤ T 119 := by
  have aux (j : ℕ) (hl : 119 ≤ j) (hu : j ≤ 144) :
      T j ≤ T 119 + Smooth.Ledger.scalar j * T 144 := by
    induction j, hl using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (mul_nonneg (by unfold Smooth.Ledger.scalar; positivity) (by linarith only [hm]))
    | succ i hi ih =>
      have step := h.step i hu
      rw [(Relax.Scalar.later (by omega : 67 ≤ i)).1,
        (Relax.Scalar.later (by omega : 67 ≤ i)).2, ForecastPower.fixed_eq (Or.inr (by omega))] at step
      have hn : 0 ≤ ForecastPower.coeff i := by unfold ForecastPower.coeff; positivity
      have hs := Smooth.relative (c := Smooth.Ledger.scalar (i+1) - Smooth.Ledger.scalar i) hm (hb i (by omega) hu)
        hn (forecastF_nonneg i) (by linarith only [Smooth.Ledger.scalar_debit (by omega) hu])
      linarith only [ih (by omega), (le_abs_self _).trans step, hs]
  have hc : Smooth.Ledger.scalar 144 ≤ 0.025 := by
    have h₁ : (Smooth.Ledger.past 144 : ℝ) ≤ 25000000000 := by exact_mod_cast Smooth.Ledger.endpoints.2.2.2
    unfold Smooth.Ledger.scalar
    linarith only [h₁]
  linarith only [aux 144 (by decide) le_rfl,
    mul_le_mul_of_nonneg_right hc (by linarith only [hm] : 0 ≤ T 144)]

theorem initial_mass (h : State A β t) :
    0.975 * total A β t 144 ≤ total A β t 119 :=
  earlier (b := B A β t) ⟨h.laws.early.delay, fun _ hj =>
    Relax.step checked_profile h.laws.seed h.laws.weighted h.laws.positive hj⟩
    h.floor (fun i hi hu =>
      (Smooth.scale_bounds checked_profile h.laws h.score).2.2 i hi (by omega))

private theorem early_pairing (h : State A β t) (hl : 119 ≤ j) (hu : j < 125)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (hf : ForecastTest F)
    {δ : ℝ} (hδ : |δ| ≤ forecastF j) :
    Active.clock A β t j (waitAvg (q - curQ j) F) ≤
      booked A β t j + (∑ S ∈ window j, residueAvg q
        (fun x => hist A β t j q S x * suffixLaw q S F x)) - δ +
      (Early.charge (j+1) - Early.charge j) * total A β t 144 := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A β t j q i x ∧
      hist A β t j q i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.laws.weighted hj.le _ _ i x, hist_cap h.laws.seed h.laws.weighted
      h.laws.positive hj hqt i x⟩
  have hh := error_step (δ := δ) (r := Early.fixed j)
    (f' := fun i => suffixLaw q i F) (b := 16 / 2 ^ 44)
    hq ha (fun i _ => Early.bands checked_profile.fifth hl hu hq hqt i hf)
    (B_hist h.laws.seed β t hj.le q) rfl rfl (Early.square hl hu) (add_le_add le_rfl hδ)
  have ht := clock_proj h.laws.seed β t hj.le hq hf
  have he : 0 ≤ Early.slope j := by unfold Early.slope; positivity
  have hr : 0 ≤ Early.fixed j := add_nonneg (by positivity) (forecastF_nonneg j)
  have hd := Smooth.relative (c := Early.charge (j+1) - Early.charge j)
    h.floor ((Smooth.scale_bounds checked_profile h.laws h.score).2.2 j (by omega) (by omega)) he hr (by linarith only [Early.debit hl hu])
  linarith only [ht, (abs_le.mp hh).1,hd]

private theorem early_step (h : State A β t) (hl : 119 ≤ j) (hu : j < 125) (hf : ForecastTest F) :
    Active.clock A β t j (waitAvg (d (j+4) - d (j+3)) F) ≤
      Active.clock A β t (j+1) F +
      (Early.charge (j+1) - Early.charge j) * total A β t 144 := by
  have hj : j < 256 := by omega
  have hh := early_pairing h hl hu (cur_le_next hj) le_rfl hf (Smooth.deletion h.laws (by omega) (by omega))
  have hn := clock_next_le h.laws.seed h.laws.weighted h.laws.decreasing t
    (by omega : 30 ≤ j) hj hf
  have h₁ : d j ≤ d (j+3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j+4) - d (j+3) by unfold nextQ curQ; omega] at hh
  unfold clockDeletion at hh
  linarith only [hh,hn]

private theorem early_compare (h : State A β t) (hl : 119 ≤ i) (hij : i ≤ j)
    (hu : j ≤ 125) (hk : d (j+3) ≤ K) (hf : ForecastTest F) :
    Active.clock A β t i (waitAvg (K - d (i+3)) F) ≤
      Active.clock A β t j (waitAvg (K - d (j+3)) F) +
      (Early.charge j - Early.charge i) * total A β t 144 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ht := (grid (j := j) (by omega)).later
    rw [show j+1+3 = j+4 by omega] at hk ⊢
    have hp := ih (by omega) (ht.le.trans hk)
    rw [show K - d (j+3) = d (j+4) - d (j+3) + (K - d (j+4)) by omega, waitAvg_add hf] at hp
    have hs := early_step h (by omega : 119 ≤ j) (by omega) (hf.avg (K - d (j+4)))
    linarith only [hp,hs]

private theorem late_transport (h : State A β t) (hl : 125 ≤ i) (hij : i ≤ j)
    (hu : j < 253) (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    Active.clock A β t i (waitAvg (K - d (i+3)) (finalMark c K)) ≤
      booked A β t j + pending c A β t j K +
      (Half.Ledger.charge 253 - Half.Ledger.charge i) * total A β t 144 := by
  have hq : curQ j ≤ K - d j := Nat.sub_le_sub_right hk _
  have hqt : K - d j ≤ nextQ j := Nat.sub_le_sub_right hK _
  have hp := Half.State.pairing h (hl.trans hij) hu hq hqt (final_test c K) (δ := 0)
    (by simpa using forecastF_nonneg j)
  have h₁ : d j ≤ d (j+3) := d_le (by omega) (by omega)
  have ht := h.compare hl hij hu hk (final_test c K)
  rw [show K - d j - curQ j = K - d (j+3) by unfold curQ; omega,
    hist_pair_sum h.laws.seed β t (by omega : j ≤ 256) (K - d j)
      (fun S => suffixLaw (K - d j) S (finalMark c K)),sub_zero] at hp
  have hc := mul_le_mul_of_nonneg_right
    (Half.State.charge_le (by omega : 125 ≤ j+1) hu (by decide))
    (by linarith only [h.floor] : 0 ≤ total A β t 144)
  simp only [pending,row,branch,mul_assoc] at hp ⊢
  linarith only [hp,ht,hc]

theorem transfer (c : Design) (h : State A β t) (hl : 125 ≤ j)
    (hu : j < 253) (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    Active.clock A β t 119 (waitAvg (K - d (119+3)) (finalMark c K)) ≤
      booked A β t j + pending c A β t j K + 0.409 * total A β t 144 := by
  have ha := early_compare (i := 119) (j := 125) (K := K) h le_rfl (by decide) le_rfl
    ((d_le (by omega : 125+3 ≤ j+3) (by omega)).trans hk) (final_test c K)
  have hb := late_transport (i := 125) (c := c) h le_rfl hl hu hk hK
  have hc : Early.charge 125 - Early.charge 119 ≤ 0.193 := by
    have he : (Early.cost 125 : ℝ) ≤ 193000000000 := by exact_mod_cast Early.endpoints.2
    unfold Early.charge
    rw [Early.endpoints.1,Nat.cast_zero]
    linarith only [he]
  have hd : Half.Ledger.charge 253 - Half.Ledger.charge 125 ≤ 0.216 := by
    have he : (Half.Ledger.cost 253 : ℝ) ≤ 216000000000 :=
      by exact_mod_cast Half.Ledger.endpoints.2.1
    unfold Half.Ledger.charge
    rw [Half.Ledger.endpoints.1,Nat.cast_zero]
    linarith only [he]
  have hm : 0 ≤ total A β t 144 := by linarith only [h.floor]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hc hm,mul_le_mul_of_nonneg_right hd hm]

#print axioms initial_mass
#print axioms transfer

end CollatzLocal.Narrow.Fourth.JointClock
end
