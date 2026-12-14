module

public import Level.Count.Comparison.ActiveDefs

/-! # Packing and offset estimates in real variables -/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {j q S : ℕ} {u v : BWord}

theorem scale_pos : 0 < scale := by unfold scale; positivity

/-- An integer comparison for the cost of each trit. -/
theorem power_pay {a b c : ℕ} (h : 317 * a + 200 * b ≤ 200 * c) :
    (3 : ℝ) ^ a * 2 ^ b ≤ 2 ^ c := by
  have h3 : (3 : ℝ) ^ 200 ≤ 2 ^ 317 := by
    exact_mod_cast (by decide +kernel : (3 : ℕ) ^ 200 ≤ 2 ^ 317)
  apply le_of_pow_le_pow_left₀ (n := 200) (by decide) (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm a 200, Nat.mul_comm b 200, Nat.mul_comm c 200, pow_mul 3 200]
  calc
    _ ≤ ((2 : ℝ) ^ 317) ^ a * 2 ^ (200 * b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 _) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) h

theorem packing (hj : j < 256) (hq : q ≤ nextQ j) (hs : S ∈ window j) :
    (3 : ℝ) ^ (q + d j) / 2 ^ S ≤ 1 / 2 ^ 77 := by
  have h1 := (grid hj).pack
  have h2 := (mem_window.mp hs).1
  have h3 := d_le (i := j) (j := j + 4) (by omega) (by omega)
  unfold nextQ at hq
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact power_pay (by omega)

/-- The unused zeros of a binary word only decrease its offset. -/
theorem boff_count_bound (v : BWord) :
    (boff v : ℝ) ≤ (3 / 2 : ℝ) ^ ones v - 1 := by
  induction v with
  | nil => simp [boff]
  | cons b v ih =>
    have h0 : (0 : ℝ) ≤ boff v := Rat.cast_nonneg.mpr (boff_nonneg v)
    cases b
    · rw [show ones (false :: v) = ones v by simp [ones], boff]
      norm_num
      linarith only [ih, h0]
    · rw [show ones (true :: v) = ones v + 1 by simp [ones], boff, pow_succ]
      norm_num
      linarith only [ih]

theorem block_offset (hj : j < 256) (hs : u.length ∈ window j) (hu : ones u = d j)
    (hv : ones v = d (j + 1) - d j) :
    (bwt u : ℝ) * (boff v : ℝ) ≤ 1 / 2 ^ 100 := by
  have hp : (3 : ℝ) ^ (d j + ones v) * 2 ^ 100 ≤ 2 ^ (u.length + ones v) := by
    have h1 := (grid hj).offset
    have h2 := (mem_window.mp hs).1
    exact power_pay (by omega)
  have hwt : (bwt u : ℝ) = 3 ^ d j / 2 ^ u.length := by simp [bwt, hu]
  rw [hwt]
  refine (mul_le_mul_of_nonneg_left
    ((boff_count_bound v).trans (sub_le_self _ zero_le_one)) (by positivity)).trans ?_
  rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hp

theorem cur_le_next (hj : j < 256) : curQ j ≤ nextQ j :=
  Nat.sub_le_sub_right (grid hj).later.le _

theorem next_add (hj : j < 256) :
    nextQ j = curQ (j + 1) + (d (j + 1) - d j) := by
  have h0 := (grid hj).lt
  have h1 := d_le (i := j + 1) (j := j + 4) (by omega) (by omega)
  unfold nextQ curQ
  rw [show j + 1 + 3 = j + 4 by omega]
  omega

theorem q_look (hj : j ≤ 256) : d (j + look j) - d j ≤ curQ j := by
  have hl := look_le j
  exact Nat.sub_le_sub_right (d_le (by omega : j + look j ≤ j + 3) (by omega)) _

end CollatzLocal.Narrow.Active
end
