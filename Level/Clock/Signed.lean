module

public import Level.Clock.Reference

/-!
# Signed first moments at high generations

The loss from the earlier projection stays small enough for both linear
tests. We use the previous second-moment estimate without this change.
-/

@[expose] public section
namespace CollatzLocal.Gate.Fine

open Finset CollatzPosDens.Level.FixedTime
open CollatzLocal.Five LateMoment LatePair LateSchedule LatePrices
open CollatzLocal.Gate.Smooth

variable {t j q L : ℕ} {V W : Finset BWord}

theorem signed_subset (ht : 1 ≤ t) (hM : Comparison (masses t))
    (hw : W ⊆ parents j) (hl : (2 : ℝ) ^ 46 ≤ lateLength j) (hj : Middle j) (h : Window j L q V)
    (hr : ∀ v ∈ V, |delta (lateLength j) L (ones v)| ≤ 7)
    (hclose : (∑ u ∈ W, one t j u) ≤ (∑ u ∈ W, ∑ v ∈ V, rawTerm t (u ++ v)) +
      0.0000004 * masses t 1) (p : Bool) :
    ∑ u ∈ W, part t V (signed p (lateLength j) L) u ≤ 0.0132 * masses t 1 := by
  obtain ⟨i, pr⟩ := prefix_exists hl hj.2
  have hh := pr.bits.trans h.head
  have ht' := ledger ht hw (by norm_num : (0 : ℝ) ≤ 3.5051) pr.mid pr.trits
    h.subset h.counts h.fit h.width (pr.trits.trans h.floor) h.precision hh
    (test_range p (lateLength j) L) (fun _ hd =>
      short_mean hh (hd.trans pr.radius) (by have := (late_bounds j).1; omega) h.small p)
  have c := pr.columns hM.base
  have htest : total t W V (test p (lateLength j) L) ≤
      3.5051 * ((∑ u ∈ W, one t j u) + 0.000134 * masses t 1) + 0.000941 * masses t 1 := by
    linarith only [ht', c.D_le hM.base (hM.mass_le j), c.pair_first hM.base (hM.mass_le j),
      c.pair_second hM.base, marker_low_error hM hj, hM.base]
  have hsum : 2 * total t W V (test p (lateLength j) L) =
      7 * (∑ u ∈ W, ∑ v ∈ V, rawTerm t (u ++ v)) +
      ∑ u ∈ W, part t V (signed p (lateLength j) L) u := by
    simp only [total, part, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v hv => ?_
    unfold signed
    linear_combination (rawTerm t (u ++ v)) * test_eq p (hr v hv)
  linarith only [htest, hsum, hclose, one_upper hM hw, hM.base]

theorem pair_linear (ht : 1 ≤ t) (hM : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hl : (2 : ℝ) ^ 46 ≤ lateLength j) (hj : Middle j) (hn : Middle (j + 1)) {w : BWord → ℝ}
    (hw : ∀ u ∈ parents j, 0 ≤ w u ∧ w u ≤ 1) :
    (∑ u ∈ parents j, w u * part t (both j) (signed true (lateLength j) (jointLength j)) u)
      ≤ 0.0132 * masses t 1 := by
  refine weighted hw fun W hW => Fine.signed_subset ht hM hW hl hj (double_window hj)
    (pair_delta hj hn) ?_ true
  have he : ∑ u ∈ W, ∑ v ∈ both j, rawTerm t (u ++ v) = ∑ u ∈ W, two t j u := by
    refine sum_congr rfl fun u _ => ?_
    rw [both, sum_concat (block_subset _ _)]
    simp only [two, one, block, List.append_assoc]
  rw [he]
  linarith only [(abs_le.mp (hs.direct hW)).1, E_le j hM.base (hM.mass_le j)]

theorem single_linear (ht : 1 ≤ t) (hM : Comparison (masses t))
    (hl : (2 : ℝ) ^ 46 ≤ lateLength j) (hj : Middle j) {w : BWord → ℝ}
    (hw : ∀ u ∈ parents j, 0 ≤ w u ∧ w u ≤ 1) :
    (∑ u ∈ parents j, w u * part t (block j) (signed false (lateLength j) (B j)) u)
      ≤ 0.0132 * masses t 1 := by
  refine weighted hw fun W hW => Fine.signed_subset ht hM hW hl hj (first_window hj) ?_ ?_ false
  · intro v hv
    change |((ones v : ℝ) - (B j : ℝ)/2) / root j| ≤ 7
    rw [abs_div, abs_of_pos (root_pos j), div_le_iff₀ (root_pos j)]
    linarith only [block_delta hj hv, root_pos j]
  · change (∑ u ∈ W, one t j u) ≤ (∑ u ∈ W, one t j u) + _
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (b_pos hM.base).le)

end CollatzLocal.Gate.Fine
end
