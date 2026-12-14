module

public import Level.Count.Comparison.LateInput
public import Level.Count.Comparison.LateSeedLift
import Level.Five.ParentPair

/-!
# Initial mass of the projected terminal visits

The clock window at the last finite forecast fits between the two
endpoint tests for the remaining fair stream. The lower bound needs
only this window and the upper time bound at the earlier parent.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {t H U : ℕ} {L : ℝ} {W : Finset BWord}

private theorem central_filter_mem (A : Finset BWord) (T : ℕ) (v : BWord) :
    v ∈ A.filter (fun w => ones w = 38539885 ∧ w.getLast? = some true ∧
      2 * 249848476 ≤ T + w.length + 70380 ∧ T + w.length ≤ 2 * 249848476 + 170000) →
    ones v = 38539885 ∧ v.getLast? = some true ∧
      2 * 249848476 ≤ T + v.length + 70380 ∧ T + v.length ≤ 2 * 249848476 + 170000 :=
  fun hv => (mem_filter.mp hv).2

/-- The clock and count restrictions alone, independent of the enumeration bound. -/
theorem lateCentral_mem {T : ℕ} {v : BWord} :
    v ∈ lateCentral T → ones v = 38539885 ∧ v.getLast? = some true ∧
      2 * 249848476 ≤ T + v.length + 70380 ∧ T + v.length ≤ 2 * 249848476 + 170000 :=
  central_filter_mem (wordsUpTo (2 * 249848476 + 170000)) T v

private theorem seed_dates (hl : 149999998 ≤ L) (hH : L + 70498 ≤ clockGamma * (H : ℝ)) :
    249848476 < H := by
  have hs : (249848476 : ℝ) < H := by
    linarith only [hl, hH,
      mul_le_mul_of_nonneg_right clockGamma_bounds.2.le (Nat.cast_nonneg H)]
  exact_mod_cast hs

private theorem seed_initial_clocks {A : Finset BWord} {T : ℕ} (hl : 149999998 ≤ L)
    (hH : L + 70498 ≤ clockGamma * (H : ℝ)) (ht : T ≤ 2 * 211308591 + 1172892)
    (hw : ∀ v ∈ A, ones v = 38539885 ∧ v.getLast? = some true ∧
      2 * 249848476 ≤ T + v.length + 70380 ∧ T + v.length ≤ 2 * 249848476 + 170000) :
    let ℓ := L - (T : ℝ) + L3 * 211308591
    0 ≤ ℓ ∧ ∀ v ∈ A, ones v = 38539885 ∧ v.getLast? = some true ∧
      v.length < lateB ℓ 38539885 ∧
      lateB ℓ (H - 211308591) ≤ v.length + 2 * (H - 211308591 - 38539885) := by
  have hgt := seed_dates hl hH
  have hg := clockGamma_bounds.2
  rw [clockGamma] at hg hH
  have ht' : (T : ℝ) ≤ 2 * 211308591 + 1172892 := by exact_mod_cast ht
  refine ⟨by linarith only [ht', hg, hl], ?_⟩
  intro v hv
  obtain ⟨ho, he, ha, hb⟩ := hw v hv
  refine ⟨ho, he, Nat.lt_ceil.mpr ?_, Nat.ceil_le.mpr ?_⟩
  · have hb' : (T : ℝ) + v.length ≤ 2 * 249848476 + 170000 := by exact_mod_cast hb
    push_cast
    linarith only [hl, hg, hb']
  have ha' : (2 : ℝ) * 249848476 ≤ T + (v.length : ℝ) + 70380 := by exact_mod_cast ha
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 38539885 ≤ H - 211308591),
    Nat.cast_sub (by omega : 211308591 ≤ H)]
  push_cast
  linarith only [ha', hH]

private theorem seed_initial_word {A : Finset BWord} {u : BWord} (hl : 149999998 ≤ L)
    (hH : L + 70498 ≤ clockGamma * (H : ℝ)) (hU : H ≤ U)
    (hu : u.length ≤ 2 * 211308591 + 1172892)
    (hw : ∀ v ∈ A, ones v = 38539885 ∧ v.getLast? = some true ∧
      2 * 249848476 ≤ u.length + v.length + 70380 ∧
      u.length + v.length ≤ 2 * 249848476 + 170000) :
    1 / 4 * (∑ v ∈ A, rawTerm t (u ++ v)) ≤
      rawTerm t u * proj 38539885 (groupMass U
        (lateVisits (L - (u.length : ℝ) + L3 * 211308591) 38539885 (H - 211308591)))
        ((bsrc u t).num : ResidueGroup U) := by
  obtain ⟨hℓ, hA⟩ := seed_initial_clocks hl hH hu hw
  have hgt := seed_dates hl hH
  have hD : ∀ v ∈ A, ones v ≤ U := by
    intro v hv
    rw [(hA v hv).1]
    omega
  rw [← weigh_word t u hD, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (rawTerm_nonneg _ _)
  exact late_seed_lift hℓ (by omega) ((Nat.sub_le _ _).trans hU) hA _

/-- The terminal sum projected to the final finite date has scaled mass at least 0.001. -/
theorem late_seed_lower (hi : LateInput t W) (hl : 149999998 ≤ L)
    (hH : L + 70498 ≤ clockGamma * (H : ℝ)) (hU : H ≤ U) :
    0.001 ≤ 3 * 2 ^ 65 * ∑ u ∈ W, rawTerm t u * proj 38539885 (groupMass U
      (lateVisits (L - (u.length : ℝ) + L3 * 211308591) 38539885 (H - 211308591)))
      ((bsrc u t).num : ResidueGroup U) := by
  calc
    _ = (1 / 4 : ℝ) * 0.004 := by norm_num
    _ ≤ 1 / 4 * (3 * 2 ^ 65 * ∑ u ∈ W, ∑ v ∈ lateCentral u.length, rawTerm t (u ++ v)) :=
      mul_le_mul_of_nonneg_left hi.central (by norm_num)
    _ = 3 * 2 ^ 65 * ∑ u ∈ W, 1 / 4 * ∑ v ∈ lateCentral u.length, rawTerm t (u ++ v) := by
      rw [← mul_sum, mul_left_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (by positivity)
      exact seed_initial_word (A := lateCentral u.length) hl hH hU
        (hi.shape u hu).2.2.2.1 (fun v => lateCentral_mem (T := u.length) (v := v))

end CollatzLocal.Narrow
end
