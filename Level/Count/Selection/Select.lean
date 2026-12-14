module

public import Level.FixedTime.Transfer

/-!
# Conditional selection of trit classes

On a discarded row we only pay for the failures. Completing a square
before summing charges the constant term only on discarded rows.
The estimates below use unnormalised sums on finite sets of addresses.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset

noncomputable def liftSum (A : Finset ℕ) (k n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ y ∈ A, ∑ v ∈ range n, f (y + k * v)

/-- The moment conditions require a one-sided bound only on failed lifts. -/
structure SelectMoments (A F : Finset ℕ) (k n : ℕ) (M X R : ℕ → ℝ) : Prop where
  lower : (A.card : ℝ) * (0.885 * (8.2 - 0.000000001)) ≤ ∑ y ∈ A, M y
  cap : ∀ y ∈ A, M y ≤ 0.886 * 0.376 * 136
  failure : ∀ y ∈ A, ∀ v ∈ range n, y + k * v ∉ F →
    M y ≤ 5.765 - X (y + k * v) + |R (y + k * v)|
  square : liftSum A k n (fun t => X t ^ 2) ≤
    (A.card : ℝ) * n * 0.041750169 ^ 2
  remainder : liftSum A k n (fun t => |R t|) ≤
    (A.card : ℝ) * n * 0.000000001

private theorem select_row (n : ℕ) (D : Finset ℕ) (hd : D ⊆ range n)
    (m : ℝ) (X R : ℕ → ℝ) (hm : m ≤ 0.886 * 0.376 * 136)
    (hf : ∀ v ∈ D, m ≤ 5.765 - X v + |R v|) :
    (n : ℝ) * (m - 6.2367) ≤
      (if 512 * D.card ≤ n then (n : ℝ) * 39.069796 else 0) +
        512 * (0.53 * (∑ v ∈ range n, X v ^ 2) + ∑ v ∈ range n, |R v|) := by
  have hp : 0 ≤ 512 * (0.53 * (∑ v ∈ range n, X v ^ 2) + ∑ v ∈ range n, |R v|) :=
    by positivity
  split
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (by linarith only [hm]) (Nat.cast_nonneg n)) hp
  rename_i hd'
  rw [zero_add]
  rcases le_total (m - 6.2367) 0 with hlow | hhigh
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hlow).trans hp
  have hsize : (n : ℝ) ≤ 512 * D.card := by exact_mod_cast (le_of_not_ge hd')
  have hsum : (D.card : ℝ) * (m - 6.2367) ≤
      0.53 * (∑ v ∈ range n, X v ^ 2) + ∑ v ∈ range n, |R v| := by
    calc
      _ = ∑ _v ∈ D, (m - 6.2367) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ D, (0.53 * X v ^ 2 + |R v|) := by
        refine sum_le_sum fun v hv => ?_
        linarith only [hf v hv, sq_nonneg (53 * X v + 50)]
      _ ≤ ∑ v ∈ range n, (0.53 * X v ^ 2 + |R v|) :=
        sum_le_sum_of_subset_of_nonneg hd fun _ _ _ => by positivity
      _ = _ := by rw [sum_add_distrib, ← mul_sum]
  exact (mul_le_mul_of_nonneg_right hsize hhigh).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (by norm_num))

/-- At least 1.4 percent of the rows have failure fraction at most 1/512. -/
theorem select_rows {A F : Finset ℕ} {k n : ℕ} {M X R : ℕ → ℝ}
    (hn : 0 < n) (h : SelectMoments A F k n M X R) :
    ∃ C ⊆ A, 140 * A.card ≤ 10000 * C.card ∧
      ∀ y ∈ C, 512 * #{v ∈ range n | y + k * v ∉ F} ≤ n := by
  let D (y : ℕ) := (range n).filter fun v => y + k * v ∉ F
  let C := A.filter fun y => 512 * (D y).card ≤ n
  refine ⟨C, filter_subset _ _, ?_, fun y hy => (mem_filter.mp hy).2⟩
  have hall : (n : ℝ) * ((∑ y ∈ A, M y) - A.card * 6.2367) ≤
      (n : ℝ) * (C.card * 39.069796) + 512 *
        (0.53 * liftSum A k n (fun t => X t ^ 2) + liftSum A k n (fun t => |R t|)) := by
    have hs := sum_le_sum (s := A) fun y hy =>
      select_row n (D y) (filter_subset _ _) (M y)
        (fun v => X (y + k * v)) (fun v => R (y + k * v)) (h.cap y hy)
        (fun v hv => h.failure y hy v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
    simpa only [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_filter,
      sum_const, nsmul_eq_mul, liftSum, C] using hs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : (140 : ℝ) * A.card ≤ 10000 * C.card := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [hall, h.square, h.remainder, mul_le_mul_of_nonneg_left h.lower hn'.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) hn'.le]
  exact_mod_cast hc

def native600 : Finset ℕ :=
  (range (3 ^ 559)).image fun u => 23967703934892055739 + 3 ^ 41 * u

theorem card_native600 : native600.card = 3 ^ 559 := by
  have hinj : Function.Injective fun u : ℕ => 23967703934892055739 + 3 ^ 41 * u :=
    fun _ _ h => mul_left_cancel₀ (by positivity) (Nat.add_left_cancel h)
  rw [native600, card_image_of_injective _ hinj, card_range]

theorem select_lift_lt {y u m n : ℕ} (hy : y < m) (hu : u < n) :
    y + m * u < m * n := by
  calc
    _ < m + m * u := Nat.add_lt_add_right hy _
    _ = m * (u + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hu

theorem mem_native600 {y : ℕ} (hy : y ∈ native600) :
    y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739 := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
  have h : 23967703934892055739 < (3 : ℕ) ^ 41 := by decide
  constructor
  · exact (select_lift_lt h (mem_range.mp hu)).trans_eq (pow_add 3 41 559).symm
  · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt h)

/-- The fine target may be any predicate that contains all certified successes. -/
theorem select600 {Good : ℕ → Prop} {F : Finset ℕ} {M X R : ℕ → ℝ}
    (h : SelectMoments native600 F (3 ^ 600) (3 ^ 1800) M X R)
    (hf : ∀ t ∈ F, t < 3 ^ 2400 ∧ Good t) :
    ∃ C F : Finset ℕ, 138 * 3 ^ 559 ≤ 10000 * C.card ∧
      (∀ y ∈ C, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) ∧
      (∀ y ∈ C, 512 * #{v ∈ range (3 ^ 1800) | y + 3 ^ 600 * v ∉ F} ≤ 3 ^ 1800) ∧
      (∀ t ∈ F, t < 3 ^ 2400 ∧ Good t) := by
  obtain ⟨C,hC,hsize,hloss⟩ := select_rows (by positivity) h
  rw [card_native600] at hsize
  exact ⟨C,F,(Nat.mul_le_mul_right _ (by decide : 138 ≤ 140)).trans hsize,
    fun _ hy => mem_native600 (hC hy), hloss, hf⟩

end CollatzLocal.Narrow
end
