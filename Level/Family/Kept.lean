module

public import Level.Family.SmoothStep
public import Level.Five.Main

/-!
# A narrower window with the required one-block mass

In the middle range the cutoff on the new excess is three square
roots. On the two other ranges we keep every parent.
-/

@[expose] public section
namespace CollatzLocal.Gate.Smooth

open Finset CollatzPosDens.Level.FixedTime
open CollatzLocal.Five LateMoment LateSchedule LatePrices

variable {t j N : ℕ}

private theorem start_value (hM : Comparison (masses t))
    (hj : (lateLength j : ℝ) ≤ 1.120001 * 2 ^ 40) :
    value t j ≤ 2.2 * masses t 1 * root j := by
  have hp := root_pos j
  have hm : value t j ≤ (∑ u ∈ parents j, one t j u) * (root j / 4) := by
    rw [value, sum_mul]
    refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (one_nonneg t j u)
    have h : level j u ≤ excess j u + root j / 4 := upper hp _
    rwa [excess_zero hj hu, zero_add] at h
  rw [sum_one] at hm
  linarith only [hm, mul_le_mul_of_nonneg_right (hM.stable_next j).2 hp.le,
    mul_pos (b_pos hM.base) hp]

theorem value_bound (ht : 1 ≤ t) (hM : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hj : (lateLength j : ℝ) < 2 ^ 65) :
    value t j ≤ 2.2 * masses t 1 * root j := by
  induction j with
  | zero => exact start_value hM (Entry.reset_real.2.1.trans (by norm_num))
  | succ j ih =>
    rcases lt_or_ge (lateLength j : ℝ) (2 ^ 40) with h | h
    · exact start_value hM ((late_bounds j).2.2.trans
        (mul_le_mul_of_nonneg_left h.le (by norm_num)))
    have hlt : (lateLength j : ℝ) < lateLength (j + 1) := Nat.cast_lt.mpr (late_bounds j).2.1
    have hmid : Middle j := ⟨h, hlt.trans hj⟩
    have hn : Middle (j+1) := ⟨h.trans hlt.le, hj⟩
    have hb := b_pos hM.base
    linarith only [increment ht hM hs hmid hn, ih hmid.2,
      mul_le_mul_of_nonneg_left (root_lower j) hb.le, mul_pos hb (root_pos j)]

open scoped Classical in
noncomputable def kept (j : ℕ) : Finset BWord :=
  (parents j).filter (fun u => Middle j → center j u ≤ 3 * root j)

noncomputable def keptMass (t j : ℕ) : ℝ := ∑ u ∈ kept j, one t j u

open scoped Classical in
theorem mem_kept {u : BWord} : u ∈ kept j ↔ u ∈ parents j ∧
    (Middle j → center j u ≤ 3 * root j) := mem_filter

theorem kept_subset (j : ℕ) : kept j ⊆ parents j := fun _ h => (mem_kept.mp h).1

theorem kept_old {u : BWord} (hu : u ∈ kept j) : u ∈ retained j := by
  obtain ⟨hp,h⟩ := mem_kept.mp hu
  by_cases hj : Middle j
  · apply retained_of_excess hp
    have h₁ : center j u ≤ 3 * root j := h hj
    change max (center j u) 0 ≤ 6 * root j
    exact max_le (by linarith only [h₁,root_pos j]) (by linarith only [root_pos j])
  · rw [retained_all hj]
    exact hp

theorem outside (t j : ℕ) (hj : ¬ Middle j) : keptMass t j = masses t (j+1) := by
  have e : kept j = parents j := Subset.antisymm (kept_subset j)
    fun _ h => mem_kept.mpr ⟨h, fun x => (hj x).elim⟩
  rw [keptMass, e, sum_one]

theorem markov_kept (t j : ℕ) :
    3 * root j * masses t (j+1) ≤ 3 * root j * keptMass t j + value t j := by
  classical
  rw [← sum_one, keptMass, kept, sum_filter, value, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  by_cases h : Middle j → center j u ≤ 3 * root j
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (one_nonneg t j u) (nonneg (root_pos j) _))
  · rw [ite_eq_right h, mul_zero, zero_add, mul_comm]
    have hx : 3 * root j ≤ center j u := le_of_not_ge (fun hh => h fun _ => hh)
    exact mul_le_mul_of_nonneg_left (hx.trans (below (root_pos j) _)) (one_nonneg t j u)

theorem kept_lower (ht : 1 ≤ t) (hM : Comparison (masses t)) (hs : SubfamilyComparison t)
    (j : ℕ) : 0.14 * masses t 1 ≤ keptMass t j := by
  by_cases hj : Middle j
  · have hp := root_pos j
    have h := mul_le_mul_of_nonneg_left (hM.stable_next j).1 hp.le
    apply (mul_le_mul_iff_of_pos_left hp).mp
    linarith only [h, markov_kept t j, value_bound ht hM hs hj.2, mul_pos (b_pos hM.base) hp]
  · rw [outside t j hj]
    linarith only [(hM.stable_next j).1,hM.base]

theorem visits_lower (ht : 1 ≤ t) (hb : 0.14 ≤ massAt t 96)
    (ha : massAt t 95 ≤ 2 * massAt t 96)
    (hL : 0.2243 * (lateLength j : ℝ) ≤ clockLevel N t)
    (hU : clockLevel N t ≤ 0.2517 * lateLength j) :
    1 / 5000 ≤ ∑ u ∈ kept j,
      ∑ v ∈ visits (lateLength j) (lateEll N t (lateLength j) (ones u)),
        rawTerm t (u ++ v) := by
  have hk : 2 ^ 20 ≤ kT j := lateK_min (length_min j)
  have hc := LatePair.reference ht (kept_subset j) hk
    (LatePair.min_T j) (LatePair.B_le j)
  rw [one_weigh t j (kept j) ((high_le_block j).trans (LatePair.B_le j))] at hc
  have hp : keptMass t j - D j (masses t j) (kT j) ≤
      weigh t (kept j) (proj (kT j) (bits (lateLength j) (lateLength j))) := by
    unfold keptMass
    linarith only [(abs_le.mp hc).1]
  have hs := LatePair.subfamilies ht
  have hm := hs.comparison hb ha
  have hvi := (sub_le_sub (mul_le_mul_of_nonneg_left hp
    (by norm_num : (0 : ℝ) ≤ 0.49)) le_rfl).trans (VisitPair.bound ht (kept_subset j) hL hU)
  exact hm.terminal (fun hj => (outside t j (fun h => (not_lt.mpr h.1) hj)).ge)
    (fun _ => kept_lower ht hm hs j) hvi

end CollatzLocal.Gate.Smooth
end
