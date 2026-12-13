module

public import Level.Five.KrawPhaseWord
public import Level.Five.LateMomentDefs

/-!
# Prefix moments for complete blocks

Use the zero mean and the exact second moment after a fixed prefix.
Both signed tests are translated into nonnegative tests before use.
-/

@[expose] public section
namespace CollatzLocal.Gate.Smooth
open CollatzLocal.Five
open Finset CollatzPosDens.Level.FixedTime

private noncomputable def halfDelta (L : ℕ) (w : BWord) : ℝ :=
  (ones w : ℝ) - (L : ℝ) / 2

private theorem halfDelta_false (L : ℕ) (w : BWord) :
    halfDelta (L + 1) (false :: w) = halfDelta L w - 1 / 2 := by
  simp [halfDelta, ones]
  ring

private theorem halfDelta_true (L : ℕ) (w : BWord) :
    halfDelta (L + 1) (true :: w) = halfDelta L w + 1 / 2 := by
  simp [halfDelta, ones]
  ring

private theorem halfDelta_sum (L : ℕ) :
    ∑ w ∈ allWords L, halfDelta L w = 0 := by
  induction L with
  | zero => simp [allWords, halfDelta]
  | succ L ih =>
    calc
      _ = 2 * ∑ w ∈ allWords L, halfDelta L w := by
        rw [Kraw.sum_words_cons, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [halfDelta_false, halfDelta_true]
        ring
      _ = 0 := by rw [ih, mul_zero]

private theorem halfDelta_sq (L : ℕ) :
    ∑ w ∈ allWords L, halfDelta L w ^ 2 = (2 : ℝ) ^ L * L / 4 := by
  induction L with
  | zero => simp [allWords, halfDelta]
  | succ L ih =>
    calc
      _ = 2 * (∑ w ∈ allWords L, halfDelta L w ^ 2) +
          ∑ _w ∈ allWords L, (1 : ℝ) / 2 := by
        rw [Kraw.sum_words_cons, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun w _ => ?_
        rw [halfDelta_false, halfDelta_true]
        ring
      _ = _ := by
        rw [ih, sum_const, nsmul_eq_mul, card_allWords, pow_succ (2 : ℝ) L]
        push_cast
        ring

noncomputable def delta (S V d : ℕ) : ℝ :=
  ((d : ℝ) - (V : ℝ) / 2) / Real.sqrt S

noncomputable def tilt (p : Bool) (y : ℝ) : ℝ := if p then y else -y

noncomputable def test (p : Bool) (S V d : ℕ) : ℝ :=
  min 14 (max 0 (7 + tilt p (delta S V d))) / 2

noncomputable def squareTest (S V d : ℕ) : ℝ :=
  min 49 (delta S V d ^ 2) / 7

theorem test_range (p : Bool) (S V d : ℕ) : 0 ≤ test p S V d ∧ test p S V d ≤ 7 := by
  unfold test
  exact ⟨by positivity, by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (min_le_left _ _).trans (by norm_num)⟩

theorem squareTest_range (S V d : ℕ) :
    0 ≤ squareTest S V d ∧ squareTest S V d ≤ 7 := by
  unfold squareTest
  exact ⟨by positivity, by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 7)]
    exact (min_le_left _ _).trans (by norm_num)⟩

theorem test_bound (p : Bool) (S V d : ℕ) :
    2 * test p S V d ≤ 7 + tilt p (delta S V d) + delta S V d ^ 2 / 28 := by
  let y := tilt p (delta S V d)
  have ht : y ^ 2 = delta S V d ^ 2 := by cases p <;> simp [y, tilt]
  have hp : max 0 (7 + y) ≤ 7 + y + delta S V d ^ 2 / 28 := by
    apply max_le
    · linarith only [ht, sq_nonneg (y + 14)]
    · linarith only [sq_nonneg (delta S V d)]
  unfold test
  change 2 * (min 14 (max 0 (7 + y)) / 2) ≤ 7 + y + _
  linarith only [(min_le_right (14:ℝ) _).trans hp]

theorem test_eq {S V d : ℕ} (p : Bool) (h : |delta S V d| ≤ 7) :
    2 * test p S V d = 7 + tilt p (delta S V d) := by
  have hh : |tilt p (delta S V d)| ≤ 7 := by cases p <;> simpa [tilt] using h
  obtain ⟨ha,hb⟩ := abs_le.mp hh
  rw [test, max_eq_right (by linarith : 0 ≤ 7 + tilt p (delta S V d)),
    min_eq_right (by linarith : 7 + tilt p (delta S V d) ≤ 14)]
  ring

theorem squareTest_eq {S V d : ℕ} (h : |delta S V d| ≤ 7) :
    7 * squareTest S V d = delta S V d ^ 2 := by
  have hp : delta S V d ^ 2 ≤ 49 := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    linarith only [h']
  rw [squareTest, min_eq_right hp]
  ring

private theorem first {r : ℝ} {S H V d : ℕ} (hH : H ≤ V)
    (hd : |(d : ℝ) - (H : ℝ) / 2| ≤ Real.sqrt S / r) (hS : 0 < S) (p : Bool) :
    ∑ w ∈ allWords (V-H), tilt p (delta S V (d+ones w)) ≤
      (2 : ℝ) ^ (V-H) / r := by
  let c : ℝ := (d : ℝ) - (H : ℝ) / 2
  have ht : ∀ w : BWord, delta S V (d+ones w) = (c + halfDelta (V-H) w) / Real.sqrt S := by
    intro w
    rw [delta, Nat.cast_add, halfDelta, Nat.cast_sub hH]
    unfold c
    ring
  have hsum : (∑ w ∈ allWords (V-H), delta S V (d+ones w)) =
      (2 : ℝ) ^ (V-H) * c / Real.sqrt S := by
    simp only [ht, ← sum_div, sum_add_distrib, halfDelta_sum, add_zero,
      sum_const, nsmul_eq_mul, card_allWords, Nat.cast_pow, Nat.cast_ofNat]
  have hr : 0 < Real.sqrt S := Real.sqrt_pos_of_pos (by exact_mod_cast hS)
  have h1 : |(∑ w ∈ allWords (V-H), delta S V (d+ones w))| ≤ (2 : ℝ) ^ (V-H) / r := by
    rw [hsum, abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by positivity : (0 : ℝ) < 2^(V-H)),
      div_le_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 2^(V-H))).trans_eq
      (by ring)
  cases p with
  | true => simpa only [tilt, ite_true] using (abs_le.mp h1).2
  | false =>
    simp only [tilt, Bool.false_eq_true, ite_false, sum_neg_distrib]
    linarith only [(abs_le.mp h1).1]

private theorem second {S H V d : ℕ} (hH : H ≤ V)
    (hd : |(d : ℝ) - (H : ℝ) / 2| ≤ Real.sqrt S / 32) (hS : 0 < S)
    (hV : (V : ℝ) ≤ 0.255 * S) :
    ∑ w ∈ allWords (V-H), delta S V (d+ones w) ^ 2 ≤ (2 : ℝ) ^ (V-H) * 0.065 := by
  let r : ℝ := (d : ℝ) - (H : ℝ) / 2
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hr : r ^ 2 ≤ (S : ℝ) / 1024 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs, div_pow, Real.sq_sqrt hs.le] at h
    unfold r
    linarith only [h]
  have ht : ∀ w : BWord, delta S V (d+ones w) ^ 2 =
      (r^2 + 2*r*halfDelta (V-H) w + halfDelta (V-H) w ^ 2) / S := by
    intro w
    rw [delta, div_pow, Real.sq_sqrt hs.le, Nat.cast_add, halfDelta, Nat.cast_sub hH]
    unfold r
    ring
  simp only [ht, ← sum_div, sum_add_distrib, ← mul_sum, halfDelta_sum,
    halfDelta_sq, mul_zero, add_zero, sum_const, nsmul_eq_mul,
    card_allWords, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_le_iff₀ hs]
  have hv : ((V-H : ℕ) : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have h : r^2 + ((V-H : ℕ) : ℝ)/4 ≤ 0.065 * S := by
    linarith only [hr, hv, hV, hs]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2^(V-H))]

theorem test_mean {S H V d : ℕ} (hH : H ≤ V)
    (hd : |(d : ℝ) - (H : ℝ) / 2| ≤ Real.sqrt S / 32) (hS : 0 < S)
    (hV : (V : ℝ) ≤ 0.255 * S) (p : Bool) :
    ∑ w ∈ allWords (V-H), test p S V (d+ones w) ≤ (2 : ℝ) ^ (V-H) * 3.517 := by
  have h := sum_le_sum (s := allWords (V-H)) fun w _ => test_bound p S V (d+ones w)
  simp only [← mul_sum, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul,
    card_allWords, Nat.cast_pow, Nat.cast_ofNat] at h
  linarith only [h, first hH hd hS p, second hH hd hS hV,
    show (0 : ℝ) ≤ 2^(V-H) by positivity]

theorem short_mean {S H V d : ℕ} (hH : H ≤ V)
    (hd : |(d : ℝ) - (H : ℝ) / 2| ≤ Real.sqrt S / 128) (hS : 0 < S)
    (hV : (V : ℝ) ≤ 0.255 * S) (p : Bool) :
    ∑ w ∈ allWords (V-H), test p S V (d+ones w) ≤ (2 : ℝ) ^ (V-H) * 3.5051 := by
  have h := sum_le_sum (s := allWords (V-H)) fun w _ => test_bound p S V (d+ones w)
  simp only [← mul_sum, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul,
    card_allWords, Nat.cast_pow, Nat.cast_ofNat] at h
  linarith only [h, first hH hd hS p, second hH
    (hd.trans (by linarith only [Real.sqrt_nonneg (S : ℝ)])) hS hV,
    show (0 : ℝ) ≤ 2^(V-H) by positivity]

theorem square_mean {S H V d : ℕ} (hH : H ≤ V)
    (hd : |(d : ℝ) - (H : ℝ) / 2| ≤ Real.sqrt S / 32) (hS : 0 < S)
    (hV : (V : ℝ) ≤ 0.255 * S) :
    ∑ w ∈ allWords (V-H), squareTest S V (d+ones w) ≤ (2 : ℝ) ^ (V-H) * (0.065/7) := by
  simp only [squareTest, ← sum_div]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((sum_le_sum fun _ _ => min_le_right _ _).trans (second hH hd hS hV)) (by norm_num)

end CollatzLocal.Gate.Smooth
end
