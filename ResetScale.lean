module

public import ResetLedger
public import ResetInitial
public import Level.Five.GateNarrowRelaxFinish
import all Level.Five.GateNarrowRelaxBounds
import all Level.Five.GateNarrowRelaxFinish

/-!
# The stronger lower value in the old scalar ledger

The normalized sequence increases along the first 144 comparisons.
Keep its tabulated value at 144, and apply the upper comparison from
101 to 144. Thus the earlier mass pays at least 97.5 percent of the
later one. Throughout the smoothed comparisons, the parent bound is
1.2 times the same later mass.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Smooth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

variable {T b : ℕ → ℝ} {j : ℕ}

private theorem previous :
    ∀ i < 144, 98 ≤ i → 5 * Relax.Scalar.y i ≤ 6 * Relax.Scalar.y 144 := by
  decide +kernel

theorem normalized (h : Relax.Scalar.Input T b)
    (hs : 5.02 ≤ T 0 - forecastPenalty b) (hb : ∀ i < 3, 0 ≤ b i) :
    0.064 ≤ T 144 ∧ ∀ j, 101 ≤ j → j < 144 → b j ≤ 1.2 * T 144 := by
  have h₀ : Relax.Scalar.Start T := by
    refine Relax.Scalar.entrance hs hb fun i hi => ?_
    have h' := h.step i (by omega)
    rw [abs_sub_comm] at h'
    exact (le_abs_self _).trans h'
  obtain ⟨c, hc, hm, hp⟩ := Relax.Scalar.Input.scales h h₀ 144 (by decide) le_rfl
  have hc₀ := zero_le_one.trans hc
  refine ⟨?_, ?_⟩
  · rw [hm]
    refine le_trans ?_ (le_mul_of_one_le_right (Relax.Scalar.lower_pos 144 le_rfl).le hc)
    norm_num [Relax.Scalar.lower, Relax.Scalar.endpoint.1]
  intro j hl hu
  have hz := previous (j-3) (by omega) (by omega)
  have hz' : (5 : ℝ) * Relax.Scalar.y (j-3) ≤ 6 * Relax.Scalar.y 144 := by exact_mod_cast hz
  have hdelay := h.delay (j-3) (by omega)
  rw [Nat.sub_add_cancel (by omega : 3 ≤ j)] at hdelay
  rw [hm]
  refine hdelay.trans ((hp (j-3) (by omega)).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hc₀
  unfold Relax.Scalar.lower
  linarith only [hz']

theorem relative {c e f m x : ℝ} (hm : 0.064 ≤ m) (hx : x ≤ 1.2 * m)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hc : 4.4 * e + 16 * f ≤ c) :
    e * √x + f ≤ c * m := by
  have hs : √x ≤ 4.4 * m := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith only [hm], hx.trans ?_⟩
    nlinarith only [hm]
  have hf' := mul_le_mul_of_nonneg_right (show 1 ≤ 16*m by linarith only [hm]) hf
  have hc' := mul_le_mul_of_nonneg_right hc (by linarith only [hm] : 0 ≤ m)
  linarith only [hf', hc', mul_le_mul_of_nonneg_left hs he]

theorem earlier (h : Relax.Scalar.Input T b) (hm : 0.064 ≤ T 144)
    (hb : ∀ i, 101 ≤ i → i < 144 → b i ≤ 1.2 * T 144) : 0.975 * T 144 ≤ T 101 := by
  have aux (j : ℕ) (hl : 101 ≤ j) (hu : j ≤ 144) :
      T j ≤ T 101 + Ledger.scalar j * T 144 := by
    induction j, hl using Nat.le_induction with
    | base => rw [Ledger.scalar, Ledger.endpoints.2.2.1, Nat.cast_zero, zero_div, zero_mul, add_zero]
    | succ i hi ih =>
      have step := h.step i hu
      rw [(Relax.Scalar.later (by omega : 67 ≤ i)).1,
        (Relax.Scalar.later (by omega : 67 ≤ i)).2, ForecastPower.fixed_eq (Or.inr (by omega))] at step
      have hn : 0 ≤ ForecastPower.coeff i := by unfold ForecastPower.coeff; positivity
      have hs := relative (c := Ledger.scalar (i+1) - Ledger.scalar i) hm (hb i hi hu)
        hn (forecastF_nonneg i) (by linarith only [Ledger.scalar_debit hi hu])
      linarith only [ih (by omega), (le_abs_self _).trans step, hs]
  have hc : Ledger.scalar 144 ≤ 0.025 := by
    have h₁ : (Ledger.past 144 : ℝ) ≤ 25000000000 := by exact_mod_cast Ledger.endpoints.2.2.2
    unfold Ledger.scalar
    linarith only [h₁]
  linarith only [aux 144 (by decide) le_rfl,
    mul_le_mul_of_nonneg_right hc (by linarith only [hm] : 0 ≤ T 144)]

variable {A : Finset BWord} {α : BWord → ℝ} {t : ℕ}

theorem scale_bounds (hp : Relax.Profile) (h : ForecastLaws A α t)
    (hs : 5.02 ≤ total A α t 0 - forecastPenalty (B A α t)) :
    0.064 ≤ total A α t 144 ∧ 0.975 * total A α t 144 ≤ total A α t 101 ∧
    ∀ i, 101 ≤ i → i < 185 → B A α t i ≤ 1.2 * total A α t 144 := by
  have q : Relax.Scalar.Input (total A α t) (B A α t) :=
    ⟨h.early.delay, fun _ hj => Relax.step hp h.seed h.weighted h.positive hj⟩
  obtain ⟨hm,hb⟩ := normalized q hs fun _ hi => B_nonneg h.weighted _ (by omega)
  refine ⟨hm, earlier q hm hb, ?_⟩
  intro i hi hu
  rcases lt_or_ge i 144 with hi' | hi'
  · exact hb i hi hi'
  have h₀ := h.start hs
  have he : ForecastSetup.extra (total A α t) = 0 := by
    rw [ForecastSetup.extra, max_eq_left (by linarith only [hm])]
  rw [he, add_zero] at h₀
  exact (h.scalar.later h₀ hi' (by omega)).2

#print axioms normalized
#print axioms earlier
#print axioms scale_bounds

end CollatzLocal.Narrow.Fourth.Smooth
end
