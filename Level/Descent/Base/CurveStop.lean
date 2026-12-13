module

public import Level.Descent.Base.CurveMoment

/-! The binary moment stopped at the first crossing of a chosen level. -/

@[expose] public section
namespace CollatzLocal.Curve
open CollatzLocal.Descent hiding weight span
open CollatzLocal.Line
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

variable {n b x i : ℕ} {s L : ℝ}

def Stops (L s : ℝ) (n x : ℕ) : Prop :=
  ∃ i ≤ n, L ≤ pair s i (offset x i)

open Classical in
noncomputable def saved (L s : ℝ) (n x : ℕ) : ℝ :=
  if Stops L s n x then L else pair s n (offset x n)

theorem previous : Stops L s n (x + 2 ^ n) ↔ Stops L s n x := by
  constructor <;> rintro ⟨i, hi, h⟩ <;> refine ⟨i, hi, ?_⟩
  · rwa [offset, count_period _ _ _ hi] at h
  · rwa [offset, count_period _ _ _ hi]

theorem retain (h : Stops L s n x) : saved L s (n + 1) x = L := by
  obtain ⟨i, hi, hp⟩ := h
  exact ite_eq_left ⟨i, by omega, hp⟩

theorem ongoing (h : ¬ Stops L s n x) :
    saved L s (n + 1) x ≤ pair s (n + 1) (offset x (n + 1)) := by
  unfold saved
  split
  · next hs =>
      obtain ⟨i, hi, hp⟩ := hs
      rcases Nat.eq_or_lt_of_le hi with rfl | lt
      · exact hp
      exact (h ⟨i, Nat.le_of_lt_succ lt, hp⟩).elim
  · exact le_rfl

theorem branches (n x : ℕ) (L s : ℝ) :
    saved L s (n + 1) x + saved L s (n + 1) (x + 2 ^ n) ≤ 2 * saved L s n x := by
  by_cases h : Stops L s n x
  · rw [retain h, retain (previous.mpr h), saved, ite_eq_left h, two_mul]
  rw [show saved L s n x = pair s n (offset x n) from ite_eq_right h]
  exact (add_le_add (ongoing h) (ongoing (mt previous.mp h))).trans (moment_step ..)

theorem price (n : ℕ) (L s : ℝ) :
    ∑ x ∈ range (2 ^ n), saved L s n x ≤ 2 * (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, sum_range_one, pow_zero, mul_one]
    have he : pair s 0 (offset 0 0) = 2 := by simp [pair, side, offset, oddCount]; norm_num
    unfold saved
    split
    · next h =>
        obtain ⟨i, hi, hh⟩ := h
        rwa [Nat.eq_zero_of_le_zero hi, he] at hh
    · exact he.le
  | succ n ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib]
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 2))
    rw [sum_mul]
    exact sum_le_sum fun x hx => by
      rw [Nat.add_comm (2 ^ n), mul_comm _ 2]
      exact branches ..

theorem stopped_count (hL : 0 ≤ L) (s : ℝ) (b : ℕ) (S : Finset ℕ)
    (hs : S ⊆ range (2 ^ b)) (hp : ∀ x ∈ S, Stops L s b x) :
    (S.card : ℝ) * L ≤ 2 * (2 : ℝ) ^ b := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (price b L s)
  have eq : ∑ _x ∈ S, L = ∑ x ∈ S, saved L s b x :=
    sum_congr rfl fun x hx => (show saved L s b x = L from ite_eq_left (hp _ hx)).symm
  rw [eq]
  refine sum_le_sum_of_subset_of_nonneg hs ?_
  intro x _ _
  unfold saved pair side
  split
  · exact hL
  · positivity

end CollatzLocal.Curve
end
