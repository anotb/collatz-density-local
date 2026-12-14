module

public import Level.Count.Comparison.LateGrid
public import Level.Count.Comparison.LateSpacing

/-!
# Spacing and offset reserve along the late schedule

The endpoint correction for a histogram and the offset added by any
suffix use the same bound on the number of ones. Thus the estimate
for a terminal suffix needs no restriction on its binary duration.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five

structure LateShape (j : ℕ) (u : BWord) : Prop where
  count : ones u = lateD j
  last : u.getLast? = some true
  lo : 2 * lateD j ≤ u.length + lateR j
  hi : u.length ≤ 2 * lateD j + lateR j
  left : 59 / 64 ≤ (boff u : ℝ)
  right : (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 77 - 1 / 2 ^ (78 + j)

private theorem index_margin (j : ℕ) : 100 * (79 + j) ≤ lateD j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := lateD_min j
    have h' := lateD_lower j
    omega

private theorem offset_count (w : BWord) : boff w ≤ 3 ^ ones w := by
  induction w with
  | nil => simp [boff]
  | cons b w ih =>
    rw [boff]
    cases b with
    | false =>
      rw [show ones (false :: w) = ones w by simp [ones]]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith only [ih, boff_nonneg w]
    | true =>
      rw [show ones (true :: w) = ones w + 1 by simp [ones], pow_succ]
      simp only [↓reduceIte]
      linarith only [ih, one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3) (n := ones w)]

variable {j : ℕ} {u v : BWord}

theorem LateShape.start (h : ones u = 211308591 ∧ u.getLast? = some true ∧
    2 * 211308591 ≤ u.length + 1172892 ∧ u.length ≤ 2 * 211308591 + 1172892 ∧
    59 / 64 ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 78) :
    LateShape 0 u := by
  obtain ⟨hc, ht, hl, hu, ha, hb⟩ := h
  exact ⟨hc, ht, hl, hu, ha, by linarith only [hb]⟩

theorem LateShape.pack (h : LateShape j u) {d c : ℕ}
    (hd : d ≤ lateD (j + 4)) (hc : c ≤ 79 + j) :
    (3 : ℝ) ^ d / 2 ^ u.length ≤ 1 / 2 ^ c := by
  apply dyadic_margin
  have h₁ := index_margin j
  have h₂ := lateR_le j
  have h₃ := lateD_four_upper j
  have h₄ := h.lo
  omega

theorem LateShape.increment (h : LateShape j u) (hv : ones u + ones v ≤ lateD (j + 4)) :
    (boff (u ++ v) : ℝ) ≤ (boff u : ℝ) + 1 / 2 ^ (79 + j) := by
  have hb : (boff v : ℝ) ≤ 3 ^ ones v := by exact_mod_cast offset_count v
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left hb (Rat.cast_nonneg.mpr (bwt_pos u).le)).trans ?_
  unfold bwt
  push_cast
  rw [div_mul_eq_mul_div, ← pow_add]
  exact h.pack hv le_rfl

private theorem reserve_half (j : ℕ) :
    (1 : ℝ) / 2 ^ (78 + j) = 2 * (1 / 2 ^ (79 + j)) := by
  rw [show 79 + j = 78 + j + 1 by omega, pow_succ]
  field_simp

theorem LateShape.extend (h : LateShape j u) (hv : ones v = lateStep j)
    (hlast : v.getLast? = some true)
    (hl : 2 * lateD (j + 1) ≤ u.length + v.length + lateR (j + 1))
    (hu : u.length + v.length ≤ 2 * lateD (j + 1) + lateR (j + 1)) :
    LateShape (j + 1) (u ++ v) := by
  have hc : ones u + ones v = lateD (j + 1) := by
    rw [h.count, hv, lateStep, Nat.add_sub_of_le (lateD_lt j).le]
  refine ⟨(ones_append ..).trans hc, ?_, by rwa [List.length_append],
    by rwa [List.length_append], ?_, ?_⟩
  · have hn : v ≠ [] := by rintro rfl; simp at hlast
    rwa [List.getLast?_append_of_ne_nil u hn]
  · rw [boff_append, Rat.cast_add, Rat.cast_mul]
    exact h.left.trans (le_add_of_nonneg_right (mul_nonneg
      (Rat.cast_nonneg.mpr (bwt_pos u).le) (Rat.cast_nonneg.mpr (boff_nonneg v))))
  · have he := h.increment (v := v) (hc.le.trans (lateD_mono.monotone (by omega)))
    rw [show 78 + (j + 1) = 79 + j by omega]
    linarith only [h.right, reserve_half j, he]

theorem LateShape.offset (h : LateShape j u) (hv : ones u + ones v ≤ lateD (j + 4)) :
    (boff (u ++ v) : ℝ) ≤ 1 := by
  have hp : (0 : ℝ) ≤ 1 / 2 ^ (79 + j) := by positivity
  linarith only [h.increment hv, h.right, reserve_half j, hp]

theorem late_spaced {t j T q : ℕ} {W : Finset BWord} (ht : 1 ≤ t)
    (hq : q + lateD j ≤ lateD (j + 4))
    (hw : ∀ u ∈ W, LateShape j u ∧ u.length = T) :
    Spaced q (0.8 / (3 * 2 ^ 65)) t W := by
  rcases W.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · intro g
    rw [h, weigh, sum_empty, CollatzPosDens.residueAvg_def]
    positivity
  obtain ⟨hs, rfl⟩ := hw u hu
  refine strip_spaced (S := u.length) (b := 59 / 64) (a := 1 / 2 ^ 67 + 1 / 2 ^ 77)
    (d := lateD j)
    ht (by positivity) ?_ ?_
  · intro w h
    obtain ⟨hx, he⟩ := hw w h
    refine ⟨he, hx.count, hx.left, ?_⟩
    linarith only [hx.right, show (0 : ℝ) ≤ 1 / 2 ^ (78 + j) by positivity]
  linarith only [hs.pack hq (show 79 ≤ 79 + j by omega)]

end CollatzLocal.Narrow
end
