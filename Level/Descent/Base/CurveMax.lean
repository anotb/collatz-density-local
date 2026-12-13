module

public import Level.Descent.Base.CurveStop

/-! A maximal bound at square-root scale for each block of binary digits. -/

@[expose] public section
namespace CollatzLocal.Curve
open CollatzLocal.Descent hiding weight span
open CollatzLocal.Line
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

variable {j i b n x : ℕ} {s A : ℝ}

def budget (j i : ℕ) := 2 ^ j * (i + 1) ^ 2

noncomputable def slope (j i : ℕ) : ℝ := Real.sqrt (j + 1) + i

noncomputable def width (j i b : ℕ) := 8 * slope j i * Real.sqrt b

theorem slope_ge (j i : ℕ) : 1 ≤ slope j i := by
  have hh : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) j])
  exact hh.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem price_cap (j i : ℕ) :
    2 * (budget j i : ℝ) ^ 16 ≤ Real.exp (32 * slope j i ^ 2) := by
  have hp : budget j i ≤ 2 ^ (j + 2 * i) := by
    rw [budget, pow_add, Nat.mul_comm 2 i, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := i)) _)
  have he : 2 * (budget j i : ℝ) ^ 16 ≤ 2 ^ (1 + (j + 2 * i) * 16) := by
    rw [pow_add, pow_one, pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp) _) (by norm_num)
  refine he.trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  refine le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [Real.log_two_lt_d9])) ?_
  have hh : 1 ≤ Real.sqrt ((j : ℝ) + 1) := by simp
  unfold slope
  push_cast
  nlinarith only [Real.sq_sqrt (show 0 ≤ (j : ℝ) + 1 by positivity),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) i),
    sq_nonneg (i : ℝ), Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]

theorem large_pair (_hs : 0 ≤ s) (h : A ≤ s * |offset x n| - n * s ^ 2 / 2) :
    Real.exp A ≤ pair s n (offset x n) := by
  rw [pair]
  rcases le_total 0 (offset x n) with he|he
  · rw [abs_of_nonneg he] at h
    exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr h) (Real.exp_pos _).le
  · rw [abs_of_nonpos he] at h
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    linarith only [h]

theorem stop_of_wide (hb : 0 < b) (hn : n ≤ b) (h : width j i b ≤ |offset x n|) :
    Stops (2 * (budget j i : ℝ) ^ 16) (8 * slope j i / Real.sqrt b) b x := by
  let s := 8 * slope j i / Real.sqrt b
  have hp : 0 < (b : ℝ) := by positivity
  have hw : 0 ≤ slope j i := zero_le_one.trans (slope_ge ..)
  have hs : 0 ≤ s := by unfold s; positivity
  have h1 : s * width j i b = 64 * slope j i ^ 2 := by
    unfold s width
    field_simp
    ring
  have h2 : (b : ℝ) * s ^ 2 = 64 * slope j i ^ 2 := by
    unfold s
    rw [div_pow, Real.sq_sqrt hp.le]
    field_simp
    ring
  refine ⟨n, hn, (price_cap j i).trans (large_pair hs ?_)⟩
  linarith only [mul_le_mul_of_nonneg_left h hs, h1, h2,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (sq_nonneg s)]

def Fine (j i b x : ℕ) : Prop := ∀ n ≤ b, |offset x n| ≤ width j i b

theorem deviation_count {S : Finset ℕ} (hb : 0 < b)
    (h : ∀ x ∈ S, x < 2 ^ b ∧ ¬Fine j i b x) :
    S.card * budget j i ^ 16 ≤ 2 ^ b := by
  have ht := stopped_count (L := 2 * (budget j i : ℝ) ^ 16) (by positivity)
    (8 * slope j i / Real.sqrt b) b S (fun x hx => mem_range.mpr (h x hx).1) (by
      intro x hx
      have he := (h x hx).2
      unfold Fine at he
      push Not at he
      obtain ⟨n, hn, hh⟩ := he
      exact stop_of_wide hb hn hh.le)
  exact_mod_cast (show (S.card : ℝ) * (budget j i : ℝ) ^ 16 ≤ 2 ^ b by linarith only [ht])

end CollatzLocal.Curve
end
