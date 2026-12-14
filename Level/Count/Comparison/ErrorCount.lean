module

public import Level.Count.Comparison.ErrorBands
public import Level.Five.SwapWord

/-!
# Countwise moments of stopped heads

A surviving word contributes its fair mass, that mass times its affine
slope, and that mass times one plus twice its affine offset. The three
moments close under a one-bit extension. All three vanish when the
terminal slope reaches the barrier.
-/

@[expose] public section
namespace CollatzLocal.Narrow.HeadRow
open Finset CollatzPosDens.Level.FixedTime Five

variable {H i n : ℕ} {B : ℝ} {V : Finset BWord}

noncomputable def row (B : ℝ) (H i : ℕ) (f : BWord → ℝ) : ℝ :=
  (∑ w ∈ safeHeads B H with ones w = i, f w) / 2 ^ H

noncomputable def p (B : ℝ) (H i : ℕ) := row B H i (fun _ => 1)
noncomputable def b (B : ℝ) (H i : ℕ) := row B H i (fun w => (bwt w : ℝ))
noncomputable def a (B : ℝ) (H i : ℕ) := row B H i (fun w => 1 + 2 * (boff w : ℝ))

noncomputable def prev (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => f i

open Classical in
private theorem child (B : ℝ) (H i : ℕ) (z : Bool) (f : BWord → ℝ) :
    (∑ w ∈ allWords H, if HeadSafe B (w ++ [z]) then
        (if ones (w ++ [z]) = i then f (w ++ [z]) else 0) else 0) =
      if (3 : ℝ) ^ i < B * 2 ^ (H + 1) then
        ∑ w ∈ safeHeads B H with ones w + ones [z] = i, f (w ++ [z]) else 0 := by
  classical
  rw [safeHeads, sum_filter, sum_filter, ite_sum_zero]
  refine sum_congr rfl fun w hw => ?_
  rw [headSafe_snoc, ones_append]
  by_cases ht : ones w + ones [z] = i
  · have he : (bwt (w ++ [z]) : ℝ) < B ↔ (3 : ℝ) ^ i < B * 2 ^ (H + 1) := by
      rw [bwt, ones_append, ht, List.length_append, mem_allWords.mp hw, List.length_singleton]
      push_cast
      exact div_lt_iff₀ (by positivity)
    by_cases hx : HeadSafe B w <;> simp [ht, he, hx]
  · simp [ht]

theorem row_step (B : ℝ) (H i : ℕ) (f : BWord → ℝ) :
    row B (H + 1) i f =
      if (3 : ℝ) ^ i < B * 2 ^ (H + 1) then
        (row B H i (fun w => f (w ++ [false])) +
          prev (fun j => row B H j (fun w => f (w ++ [true]))) i) / 2 else 0 := by
  classical
  rw [row, safeHeads, sum_filter, sum_filter, Swap.sum_snoc_words, sum_add_distrib,
    child B H i true f, child B H i false f]
  split_ifs
  · cases i with
    | zero =>
      simp only [show ones [true] = 1 by rfl, Nat.succ_ne_zero, filter_false, sum_empty,
        show ones [false] = 0 by rfl, zero_add, prev, add_zero, row, pow_succ,
        div_mul_eq_div_div]
    | succ i =>
      simp only [show ones [true] = 1 by rfl, Nat.succ.injEq, show ones [false] = 0 by rfl,
        Nat.add_zero, prev, row, pow_succ, div_mul_eq_div_div, add_div]
      rw [add_comm]
  · simp

theorem p_step (B : ℝ) (H i : ℕ) :
    p B (H + 1) i = if (3 : ℝ) ^ i < B * 2 ^ (H + 1) then
      (p B H i + prev (p B H) i) / 2 else 0 := by
  exact row_step B H i (fun _ => 1)

theorem b_step (B : ℝ) (H i : ℕ) :
    b B (H + 1) i = if (3 : ℝ) ^ i < B * 2 ^ (H + 1) then
      (b B H i + 3 * prev (b B H) i) / 4 else 0 := by
  have hf (w : BWord) : (bwt (w ++ [false]) : ℝ) = (bwt w : ℝ) * (1 / 2) := by
    rw [bwt_append]; norm_num [bwt, ones]
  have ht (w : BWord) : (bwt (w ++ [true]) : ℝ) = (bwt w : ℝ) * (3 / 2) := by
    rw [bwt_append]; norm_num [bwt, ones]
  rw [b, row_step]
  split
  · cases i <;> simp only [prev, b, row, hf, ht, ← sum_mul] <;> ring
  · rfl

theorem a_step (B : ℝ) (H i : ℕ) :
    a B (H + 1) i = if (3 : ℝ) ^ i < B * 2 ^ (H + 1) then
      (a B H i + prev (a B H) i + prev (b B H) i) / 2 else 0 := by
  have hf (w : BWord) : (boff (w ++ [false]) : ℝ) = (boff w : ℝ) := by
    rw [boff_append]; norm_num [boff]
  have ht (w : BWord) : (boff (w ++ [true]) : ℝ) = (boff w : ℝ) + (bwt w : ℝ) * (1 / 2) := by
    rw [boff_append]; norm_num [boff]
  rw [a, row_step]
  split
  · cases i <;> simp only [prev, a, b, row, hf, ht, mul_add, sum_add_distrib, ← mul_sum,
      ← sum_mul] <;> ring
  · rfl

theorem initial (hB : 1 < B) (i : ℕ) :
    p B 0 i = (if i = 0 then 1 else 0) ∧ b B 0 i = p B 0 i ∧ a B 0 i = p B 0 i := by
  classical
  have hz : safeHeads B 0 = {[]} := by
    ext w
    rw [mem_safeHeads, List.length_eq_zero_iff, mem_singleton]
    exact ⟨And.left, fun hw => ⟨hw, by rw [hw]; exact headSafe_nil.mpr hB⟩⟩
  simp only [p, b, a, row, hz, sum_filter, sum_singleton]
  cases i <;> simp [boff]

theorem p_mass (B : ℝ) (H i : ℕ) :
    p B H i = bmass ((safeHeads B H).filter (fun w => ones w = i)) := by
  rw [p, row, sum_div, bmass]
  exact sum_congr rfl fun _ hw => by rw [(mem_safeHeads.mp (mem_filter.mp hw).1).1, one_div]

theorem moment_bound (hv : V ⊆ safeHeads B H) (n i : ℕ) :
    countMoment n H V i ≤ a B H i + ((3 : ℝ) ^ n / 2 ^ H - 1) * p B H i := by
  have he : countMoment n H (safeHeads B H) i =
      a B H i + ((3 : ℝ) ^ n / 2 ^ H - 1) * p B H i := by
    rw [countMoment, a, p, row, row, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
    exact congrArg (· / (2 : ℝ) ^ H) (sum_congr rfl fun _ _ => by ring)
  rw [← he]
  refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ hv) ?_) (by positivity)
  intro w _ _
  have hw : (0 : ℝ) ≤ boff w := by exact_mod_cast boff_nonneg w
  positivity

open Classical in
noncomputable def breach (B : ℝ) (h : ℕ) : Finset BWord :=
  (allWords (h + 1)).filter (fun w => HeadSafe B (w.take h) ∧ ¬HeadSafe B w)

noncomputable def touch (B : ℝ) (H : ℕ) : Finset BWord :=
  (range H).biUnion (breach B)

noncomputable def hitP (B : ℝ) (H i : ℕ) :=
  bmass ((touch B H).filter (fun w => ones w = i))

theorem mem_touch {w : BWord} :
    w ∈ touch B H ↔ ∃ h < H, w.length = h + 1 ∧ HeadSafe B (w.take h) ∧ ¬HeadSafe B w := by
  classical
  simp only [touch, mem_biUnion, mem_range, breach, mem_filter, mem_allWords]

theorem touch_free (B : ℝ) (H : ℕ) : BPrefixFree (touch B H) := by
  intro u hu v hv huv
  obtain ⟨m, _, hl, _, hbad⟩ := mem_touch.mp hu
  obtain ⟨n, _, hr, hgood, _⟩ := mem_touch.mp hv
  by_cases he : u.length = v.length
  · exact huv.eq_of_length he
  have hb : u.length ≤ n := by have := huv.length_le; omega
  obtain ⟨z, rfl⟩ := huv
  rw [List.take_append, List.take_of_length_le hb] at hgood
  exact (hbad (hgood.prefix (List.prefix_append _ _))).elim

theorem touch_cover (hB : 1 < B) {w : BWord} (hw : w.length ≤ H) (hf : ¬HeadSafe B w) :
    ∃ u ∈ touch B H, u <+: w := by
  induction w using List.reverseRecOn with
  | nil => exact (hf (headSafe_nil.mpr hB)).elim
  | append_singleton u z ih =>
    have hl : (u ++ [z]).length = u.length + 1 := by simp
    by_cases hu : HeadSafe B u
    · exact ⟨_, mem_touch.mpr ⟨u.length, by omega, hl, by rw [List.take_left]; exact hu, hf⟩,
        List.prefix_rfl⟩
    obtain ⟨v, hv, h⟩ := ih (by omega) hu
    exact ⟨v, hv, h.trans (List.prefix_append _ _)⟩

theorem hitP_eq (B : ℝ) (H i : ℕ) :
    hitP B H i = ∑ h ∈ range H, bmass ((breach B h).filter (fun w => ones w = i)) := by
  classical
  simp only [hitP, bmass, touch, sum_filter]
  rw [sum_biUnion]
  intro k _ l _ hne
  refine disjoint_left.mpr fun w hw hv => ?_
  have hk := mem_allWords.mp (mem_filter.mp hw).1
  have hl := mem_allWords.mp (mem_filter.mp hv).1
  omega

open Classical in
private theorem before (B : ℝ) (H i : ℕ) :
    bmass ((allWords (H + 1)).filter (fun w => HeadSafe B (w.take H) ∧ ones w = i)) =
      (p B H i + prev (p B H) i) / 2 := by
  classical
  have he (w : BWord) (hw : w ∈ allWords H) (z : Bool) : (w ++ [z]).take H = w :=
    List.take_left' (mem_allWords.mp hw)
  have ht (w : BWord) (z : Bool) :
      ((2 : ℝ) ^ (w ++ [z]).length)⁻¹ = ((2 : ℝ) ^ w.length)⁻¹ / 2 := by
    rw [List.length_append, List.length_singleton, pow_succ, mul_inv, div_eq_mul_inv]
  cases i with
  | zero =>
    rw [prev, add_zero, p_mass, bmass, bmass, safeHeads, sum_filter, sum_filter,
      sum_filter, Swap.sum_snoc_words, sum_div]
    refine sum_congr rfl fun w hw => ?_
    rw [he w hw, he w hw, ht, ht, ones_append, ones_append, show ones [true] = 1 by rfl,
      show ones [false] = 0 by rfl]
    by_cases hg : HeadSafe B w <;> by_cases hv : ones w = 0 <;> simp [hg, hv]
  | succ i =>
    rw [prev, p_mass, p_mass, bmass, bmass, bmass, safeHeads, sum_filter, sum_filter,
      sum_filter, sum_filter, sum_filter, Swap.sum_snoc_words, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun w hw => ?_
    rw [he w hw, he w hw, ht, ht, ones_append, ones_append, show ones [true] = 1 by rfl,
      show ones [false] = 0 by rfl]
    by_cases hg : HeadSafe B w
    · simp only [hg, true_and, Nat.add_zero, Nat.succ.injEq, ↓reduceIte, add_div, ite_div,
        zero_div]
      rw [add_comm]
    · simp [hg]

theorem hitP_step (B : ℝ) (H i : ℕ) :
    hitP B (H + 1) i =
      hitP B H i + ((p B H i + prev (p B H) i) / 2 - p B (H + 1) i) := by
  classical
  rw [hitP_eq, sum_range_succ, hitP_eq, ← before, p_mass, add_right_inj,
    eq_sub_iff_add_eq, breach, safeHeads]
  simp only [bmass, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : HeadSafe B w
  · simp [hw, hw.prefix (List.take_prefix H w)]
  · by_cases hh : HeadSafe B (w.take H) <;> simp [hw, hh]

end CollatzLocal.Narrow.HeadRow
end
