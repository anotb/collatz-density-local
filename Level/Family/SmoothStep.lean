module

public import Level.Family.Signed
public import Level.Family.Huber

/-!
# Transport the smooth excess through a pair of complete blocks

The first signed coefficient depends only on the old parent.
The second depends on the parent after appending the first block.
-/

@[expose] public section
namespace CollatzLocal.Gate.Smooth

open Finset CollatzPosDens.Level.FixedTime
open CollatzLocal.Five LateMoment LateSchedule LatePrices

variable {t j : ℕ}

noncomputable def center (j : ℕ) (u : BWord) : ℝ :=
  (ones u : ℝ) - (lateLength j : ℝ) / 2 - allowance

noncomputable def level (j : ℕ) (u : BWord) : ℝ := phi (root j) (center j u)

noncomputable def tangent (j : ℕ) (u : BWord) : ℝ := slope (root j) (center j u)

noncomputable def value (t j : ℕ) : ℝ := ∑ u ∈ parents j, one t j u * level j u

theorem level_range {u : BWord} (hj : Middle j) (hu : u ∈ parents j) :
    0 ≤ level j u ∧ level j u ≤ 55 * root j := by
  have e : level j u ≤ excess j u + root j / 4 := upper (root_pos j) _
  exact ⟨nonneg (root_pos j) _, by linarith only [e, (excess_bound hj hu).2, root_pos j]⟩

theorem point (j : ℕ) (u v z : BWord) :
    level (j + 1) (u ++ v) ≤ level j u + (root (j + 1) - root j) / 4 +
      root j * (tangent j u * signed true (lateLength j) (jointLength j) (ones (v ++ z))) +
      root (j + 1) * (tangent (j + 1) (u ++ v) *
        signed false (lateLength (j + 1)) (B (j + 1)) (ones z)) +
      (root j / 4) * delta (lateLength j) (jointLength j) (ones (v ++ z)) ^ 2 := by
  let a := (ones v : ℝ) - (B j : ℝ) / 2
  let c := (ones z : ℝ) - (B (j + 1) : ℝ) / 2
  have he : center (j + 1) (u ++ v) = center j u + a := by
    rw [center, center, ones_append, LateSchedule.next, Nat.cast_add, Nat.cast_add]
    unfold a
    ring
  have hsum : delta (lateLength j) (jointLength j) (ones (v ++ z)) =
      (a+c)/root j := by
    rw [delta, jointLength, ones_append, Nat.cast_add, Nat.cast_add]
    unfold a c root
    ring
  have hdelta : delta (lateLength (j + 1)) (B (j + 1)) (ones z) = c / root (j + 1) := rfl
  have h := step (S := root (j + 1)) (root_pos j)
    (by linarith only [root_lower j, root_pos j]) (center j u) a c
  have hR := (root_pos j).ne'
  have hR' := (root_pos (j + 1)).ne'
  simp only [level, tangent, he, signed, tilt, Bool.false_eq_true, ite_true, ite_false,
    hsum, hdelta]
  refine h.trans_eq ?_
  field_simp
  ring

private noncomputable def triple (t j : ℕ) (f : BWord → BWord → BWord → ℝ) : ℝ :=
  ∑ u ∈ parents j, ∑ v ∈ block j, ∑ z ∈ block (j + 1),
    rawTerm t ((u ++ v) ++ z) * f u v z

private theorem parents_next (j : ℕ) (f : BWord → ℝ) :
    ∑ w ∈ parents (j + 1), f w = ∑ u ∈ parents j, ∑ v ∈ block j, f (u ++ v) :=
  family_sum row5 (95 + j) f

private theorem triple_next (t j : ℕ) :
    triple t j (fun u v _ => level (j + 1) (u ++ v)) = value t (j + 1) := by
  rw [value, parents_next]
  simp only [triple, one, sum_mul]

private theorem triple_old (t j : ℕ) :
    triple t j (fun u _ _ => level j u) = ∑ u ∈ parents j, two t j u * level j u := by
  simp only [triple, two, one, sum_mul]

private theorem triple_one (t j : ℕ) :
    triple t j (fun _ _ _ => 1) = masses t (j+2) := by
  rw [← sum_two]
  simp only [triple, two, one, mul_one]

private theorem triple_plus (t j : ℕ) :
    triple t j (fun u v z => tangent j u *
      signed true (lateLength j) (jointLength j) (ones (v ++ z))) =
      ∑ u ∈ parents j, tangent j u *
        part t (both j) (signed true (lateLength j) (jointLength j)) u := by
  unfold triple part
  refine sum_congr rfl fun u _ => ?_
  rw [both, sum_concat (block_subset _ _)]
  simp only [mul_sum, block, List.append_assoc]
  refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  ring

private theorem triple_minus (t j : ℕ) :
    triple t j (fun u v z => tangent (j + 1) (u ++ v) *
      signed false (lateLength (j + 1)) (B (j + 1)) (ones z)) =
      ∑ w ∈ parents (j + 1), tangent (j + 1) w *
        part t (block (j + 1)) (signed false (lateLength (j + 1)) (B (j + 1))) w := by
  rw [parents_next]
  simp only [triple, part, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  ring

private theorem triple_square (t j : ℕ) :
    triple t j (fun _ v z => delta (lateLength j) (jointLength j) (ones (v ++ z)) ^ 2) =
      total t (parents j) (both j) (fun d => delta (lateLength j) (jointLength j) d ^ 2) := by
  unfold triple total
  refine sum_congr rfl fun u _ => ?_
  rw [both, sum_concat (block_subset _ _)]
  simp only [block, List.append_assoc]

theorem sum_step (t j : ℕ) :
    value t (j + 1) ≤ (∑ u ∈ parents j, two t j u * level j u) +
      (root (j + 1) - root j) / 4 * masses t (j+2) +
      root j * (∑ u ∈ parents j, tangent j u *
        part t (both j) (signed true (lateLength j) (jointLength j)) u) +
      root (j + 1) * (∑ w ∈ parents (j + 1), tangent (j + 1) w *
        part t (block (j + 1)) (signed false (lateLength (j + 1)) (B (j + 1))) w) +
      (root j / 4) * total t (parents j) (both j)
        (fun d => delta (lateLength j) (jointLength j) d ^ 2) := by
  rw [← triple_next, ← triple_old, ← triple_one, ← triple_plus, ← triple_minus, ← triple_square]
  simp only [triple, mul_sum, ← sum_add_distrib, mul_one]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun z _ => ?_
  have h := mul_le_mul_of_nonneg_left (point j u v z)
    (rawTerm_nonneg t ((u ++ v) ++ z))
  linarith only [h]

theorem increment (ht : 1 ≤ t) (hM : Comparison (masses t)) (hs : SubfamilyComparison t)
    (hj : Middle j) (hn : Middle (j + 1)) :
    value t (j + 1) ≤ value t j + 0.122 * masses t 1 * root j := by
  have hp := root_pos j
  have hb := b_pos hM.base
  have h₀ : ∑ u ∈ parents j, two t j u * level j u ≤ value t j +
      55 * root j * E j (masses t j) :=
    marker_transfer (by positivity) (fun _ hu => level_range hj hu) fun _ hw => hs.direct hw
  have h₁ := mul_le_mul_of_nonneg_left
    (pair_linear ht hM hs hj hn (w := tangent j) (fun _ _ => slope_range _ _)) hp.le
  have h₂ := mul_le_mul_of_nonneg_left
    (single_linear ht hM hn (w := tangent (j + 1)) (fun _ _ => slope_range _ _))
    (root_pos (j + 1)).le
  have h₃ := mul_le_mul_of_nonneg_left (pair_square ht hM hj hn)
    (by positivity : 0 ≤ root j / 4)
  have h₄ := mul_le_mul_of_nonneg_left (E_le j hM.base (hM.mass_le j)) hp.le
  have h₅ := mul_le_mul_of_nonneg_left (root_upper j) hb.le
  have h₆ := mul_le_mul_of_nonneg_left (hM.stable_next (j + 1)).2
    (by linarith only [root_lower j, hp] : 0 ≤ root (j + 1) - root j)
  change (root (j + 1) - root j) * masses t (j+2) ≤ _ at h₆
  linarith only [sum_step t j, h₀, h₁, h₂, h₃, h₄, h₅, h₆, mul_pos hb hp]

end CollatzLocal.Gate.Smooth
end
