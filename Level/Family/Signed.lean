module

public import Level.Family.Subset
public import Level.Five.LateMomentExcess

/-!
# Estimating signed increments

Apply a nonnegative marker to a subfamily before subtracting its
comparison mass. To weight the resulting signed contributions in
[0,1], keep only parents whose contribution is positive.
-/

@[expose] public section
namespace CollatzLocal.Gate.Smooth

open Finset CollatzPosDens.Level.FixedTime
open CollatzLocal.Five LateMoment LatePair LateSchedule LatePrices

variable {t j q L : ℕ} {V W : Finset BWord} {p : Bool}

noncomputable def part (t : ℕ) (V : Finset BWord) (F : ℕ → ℝ) (u : BWord) : ℝ :=
  ∑ v ∈ V, rawTerm t (u ++ v) * F (ones v)

noncomputable def signed (p : Bool) (S L d : ℕ) : ℝ := tilt p (delta S L d)

theorem signed_subset (ht : 1 ≤ t) (hM : Comparison (masses t))
    (hw : W ⊆ parents j) (hj : Middle j) (h : Window j L q V)
    (hr : ∀ v ∈ V, |delta (lateLength j) L (ones v)| ≤ 7)
    (hclose : (∑ u ∈ W, one t j u) ≤ (∑ u ∈ W, ∑ v ∈ V, rawTerm t (u ++ v)) +
      0.0000004 * masses t 1) (p : Bool) :
    ∑ u ∈ W, part t V (signed p (lateLength j) L) u ≤ 0.042 * masses t 1 := by
  have htest := price ht hM hw hj h (by norm_num : (0:ℝ) ≤ 3.517)
    (test_range p (lateLength j) L) (fun _ hd =>
      test_mean h.head hd (by have := (late_bounds j).1; omega) h.small p)
  have hsum : 2 * total t W V (test p (lateLength j) L) =
      7 * (∑ u ∈ W, ∑ v ∈ V, rawTerm t (u ++ v)) +
      ∑ u ∈ W, part t V (signed p (lateLength j) L) u := by
    simp only [total, part, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v hv => ?_
    unfold signed
    linear_combination (rawTerm t (u ++ v)) * test_eq p (hr v hv)
  linarith only [htest, hsum, hclose, one_upper hM hw, hM.base]

theorem weighted {U : Finset BWord} {a f : BWord → ℝ} {A : ℝ}
    (ha : ∀ u ∈ U, 0 ≤ a u ∧ a u ≤ 1)
    (hf : ∀ W ⊆ U, ∑ u ∈ W, f u ≤ A) :
    ∑ u ∈ U, a u * f u ≤ A := by
  classical
  calc
    _ ≤ ∑ u ∈ U, if 0 ≤ f u then f u else 0 := by
      refine sum_le_sum fun u hu => ?_
      split
      · exact mul_le_of_le_one_left (by assumption) (ha u hu).2
      · exact mul_nonpos_of_nonneg_of_nonpos (ha u hu).1 (le_of_not_ge (by assumption))
    _ ≤ A := by rw [← sum_filter]; exact hf _ (filter_subset _ _)

theorem block_delta {v : BWord} (hj : Middle j) (hv : v ∈ block j) :
    |(ones v : ℝ) - (B j : ℝ) / 2| ≤ 3.001 * root j := by
  have hr : (r j : ℝ) ≤ 3.001 * root j := by
    rw [← scale_eq hj.2]
    exact radius_scale j
  exact (block_count hv).trans hr

theorem pair_delta (hj : Middle j) (hn : Middle (j + 1)) :
    ∀ w ∈ both j, |delta (lateLength j) (jointLength j) (ones w)| ≤ 7 := by
  intro w hw
  obtain ⟨⟨v,z⟩,hmem,rfl⟩ := mem_image.mp hw
  obtain ⟨hv,hz⟩ := mem_product.mp hmem
  change |((ones (v ++ z) : ℝ) - (jointLength j : ℝ) / 2) / root j| ≤ 7
  rw [abs_div, abs_of_pos (root_pos j), div_le_iff₀ (root_pos j),
    jointLength, ones_append, Nat.cast_add, Nat.cast_add]
  have h₁ := abs_le.mp (block_delta hj hv)
  have h₂ := abs_le.mp (block_delta hn hz)
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,root_upper j,root_pos j],
    by linarith only [h₁.2,h₂.2,root_upper j,root_pos j]⟩

theorem pair_square (ht : 1 ≤ t) (hM : Comparison (masses t))
    (hj : Middle j) (hn : Middle (j + 1)) :
    total t (parents j) (both j) (fun d => delta (lateLength j) (jointLength j) d ^ 2)
      ≤ 0.078 * masses t 1 := by
  have h := double_window hj
  have hb := price ht hM (Subset.refl (parents j)) hj h (by norm_num : (0:ℝ) ≤ 0.065/7)
    (squareTest_range (lateLength j) (jointLength j))
    (fun _ hd => square_mean h.head hd (by have := (late_bounds j).1; omega) h.small)
  have hs : 7 * total t (parents j) (both j) (squareTest (lateLength j) (jointLength j)) =
      total t (parents j) (both j) (fun d => delta (lateLength j) (jointLength j) d ^ 2) := by
    simp only [total, mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v hv => ?_
    rw [mul_left_comm, squareTest_eq (pair_delta hj hn v hv)]
  rw [sum_one] at hb
  linarith only [hb, hs, (hM.stable_next j).2, hM.base]

theorem pair_linear (ht : 1 ≤ t) (hM : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hj : Middle j) (hn : Middle (j + 1)) {w : BWord → ℝ}
    (hw : ∀ u ∈ parents j, 0 ≤ w u ∧ w u ≤ 1) :
    (∑ u ∈ parents j, w u * part t (both j) (signed true (lateLength j) (jointLength j)) u)
      ≤ 0.042 * masses t 1 := by
  refine weighted hw fun W hW => signed_subset ht hM hW hj (double_window hj)
    (pair_delta hj hn) ?_ true
  have he : ∑ u ∈ W, ∑ v ∈ both j, rawTerm t (u ++ v) = ∑ u ∈ W, two t j u := by
    refine sum_congr rfl fun u _ => ?_
    rw [both, sum_concat (block_subset _ _)]
    simp only [two, one, block, List.append_assoc]
  rw [he]
  linarith only [(abs_le.mp (hs.direct hW)).1, E_le j hM.base (hM.mass_le j)]

theorem single_linear (ht : 1 ≤ t) (hM : Comparison (masses t))
    (hj : Middle j) {w : BWord → ℝ} (hw : ∀ u ∈ parents j, 0 ≤ w u ∧ w u ≤ 1) :
    (∑ u ∈ parents j, w u * part t (block j) (signed false (lateLength j) (B j)) u)
      ≤ 0.042 * masses t 1 := by
  refine weighted hw fun W hW => signed_subset ht hM hW hj (first_window hj) ?_ ?_ false
  · intro v hv
    change |((ones v : ℝ) - (B j : ℝ)/2) / root j| ≤ 7
    rw [abs_div, abs_of_pos (root_pos j), div_le_iff₀ (root_pos j)]
    linarith only [block_delta hj hv, root_pos j]
  · change (∑ u ∈ W, one t j u) ≤ (∑ u ∈ W, one t j u) + _
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (b_pos hM.base).le)

end CollatzLocal.Gate.Smooth
end
