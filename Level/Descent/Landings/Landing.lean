module

public import Level.Descent.Landings.FirstAt

/-!
# Landing at any allowed site in the upper half of an interval

One extra odd departure suffices to land on an even or odd target.
The extra departure and at most six halvings fit in the same time bound.
-/

@[expose] public section
namespace CollatzLocal.Ceiling
open CollatzPosDens CollatzPosDens.Level.FixedTime Gate Finset
variable {B b n z k t N : ℕ}

private theorem choose_k (hu : ¬ 3 ∣ b) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 6 ∧ (2 ^ k * b) % 3 = 1 ∧ (2 ^ k * b) % 9 ≠ 1 := by
  rcases (by omega : b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨ b % 9 = 5 ∨
    b % 9 = 7 ∨ b % 9 = 8) with h | h | h | h | h | h
  · exact ⟨4, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨3, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨6, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨3, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨6, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨5, by decide, by decide, by norm_num; omega, by norm_num; omega⟩

theorem last_predecessor (hu : ¬ 3 ∣ b) :
    ∃ z k : ℕ, Odd z ∧ ¬ 3 ∣ z ∧ 2 * b ≤ z ∧ z ≤ 22 * b ∧
      k ≤ 6 ∧ 3*z + 1 = 2 ^ k * b := by
  obtain ⟨k, hk, hk', he, hr⟩ := choose_k hu
  have hl : 8 * b ≤ 2 ^ k * b := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk)
  have hh : 2 ^ k * b ≤ 64 * b := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk')
  have hv : (2 ^ k * b) % 2 = 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hj, pow_succ', mul_assoc]
    omega
  refine ⟨2 ^ k * b / 3, k, Nat.odd_iff.mpr ?_, ?_, ?_, ?_, hk', ?_⟩ <;> omega

theorem fast_join (hn : 0 < n) (hb : 0 < b) (hz : 2 * b ≤ z)
    (hi : t ≤ 7) (hu : FirstAt B b z t) (hB : B < 2 * b) (hf : FastAt z z n) :
    FastAt B b n := by
  obtain ⟨i, h, ht⟩ := hf
  refine ⟨t + i, h.join hu (hB.trans_le hz), Nat.le_floor ?_⟩
  have hz' : 0 < z := by omega
  have hlog : 0 ≤ Real.log ((n : ℝ) / z) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast h.start le_rfl))
  have hi' := (Nat.le_floor_iff (mul_nonneg (by norm_num) hlog)).mp ht
  have hm : Real.log 2 ≤ Real.log ((z : ℝ) / b) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hz
  have he : Real.log ((n : ℝ) / b) = Real.log ((n : ℝ) / z) + Real.log ((z : ℝ) / b) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have ht' : (t : ℝ) ≤ 7 := by exact_mod_cast hi
  rw [he, Nat.cast_add]
  linarith only [ht', hi', hm, Real.log_two_gt_d9]

/-- A uniform lower count for the first ordinary visit to [1,B]. -/
theorem fast_landing (_hb : b ≤ B) (hB : B < 2 * b) (hu : ¬ 3 ∣ b)
    (hn : 2 ^ (4269617743 : ℕ) * (22 * b) ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3 * n ∧ n < N ∧ Odd n ∧ FastAt B b n) ∧
      N ≤ 2 ^ (3746232315 : ℕ) * (22 * b) * A.card := by
  obtain ⟨z,k,ho,hz,hl,hh,hk,he⟩ := last_predecessor hu
  have final : FirstAt B b z (k+1) := by
    apply FirstAt.prepend _ (hB.trans_le hl)
    rw [collatz_of_odd ho, he]
    have e : FirstAt B b b 0 := ⟨rfl, fun j h => (Nat.not_lt_zero _ h).elim⟩
    simpa only [zero_add] using e.halves hB k
  obtain ⟨A,ha,hc⟩ := first_entry ho hz le_rfl
    ((Nat.mul_le_mul_left (2 ^ (4269617743 : ℕ)) hh).trans hn)
  refine ⟨A, fun n h => ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4⟩ := ha n h
    exact ⟨h1,h2,h3, fast_join h3.pos (by clear * - hB; omega) hl
      (Nat.succ_le_succ hk) final hB
      (fast_of_entry ho h3 h4)⟩
  · have ha' : N ≤ 2 ^ (3746232315 : ℕ) * z * A.card := by exact_mod_cast hc
    exact ha'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 ^ (3746232315 : ℕ)) hh))

end CollatzLocal.Ceiling
end
