module

public import Level.Descent.Density.Harm

/-! Removing the multiples of three in each group of sixteen high digits. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

private theorem avoids_scale {x : ℕ} (h : x % 2 = 1 ∨ x % 3 ≠ 0) :
    tmap x % 3 ≠ 0 := by
  unfold tmap
  split <;> omega

theorem unit_cut {x t : ℕ} (hx : Odd x) (ht : 0 < t) : advance x t % 3 ≠ 0 := by
  induction t,ht using Nat.le_induction with
  | base => exact avoids_scale (.inl (Nat.odd_iff.mp hx))
  | succ i _ ih =>
    rw [advance,Function.iterate_succ_apply']
    exact avoids_scale (.inr ih)

theorem high_price {e : ℕ} (he : e < 3) :
    ∑ j ∈ (Ico 16 32).filter (fun j : ℕ => j % 3 ≠ e), 1 / (j : ℝ) ≤ 0.494 := by
  rw [sum_filter, sum_Ico_eq_sum_range]
  interval_cases e <;> norm_num [sum_range_succ]

theorem omit_trit (a d : ℕ) (hd : d % 3 ≠ 0) :
    ∃ e < 3, ∀ j, (a + d * j) % 3 ≠ 0 → j % 3 ≠ e := by
  by_cases h : d % 3 = 1
  · refine ⟨(3 - a % 3) % 3, Nat.mod_lt _ (by decide), ?_⟩
    intro j hj
    rw [Nat.add_mod, Nat.mul_mod, h, one_mul] at hj
    omega
  · have h2 : d % 3 = 2 := by omega
    refine ⟨a % 3, Nat.mod_lt _ (by decide), ?_⟩
    intro j hj
    rw [Nat.add_mod, Nat.mul_mod, h2] at hj
    omega

theorem price_block {n : ℕ} {S : Finset ℕ}
    (h : ∀ x ∈ S, 2 ^ (n + 4) ≤ x ∧ x < 2 ^ (n + 4 + 1) ∧ x % 3 ≠ 0)
    {a : ℕ} (ha : ∀ x ∈ S, x % 2 ^ n = a) :
    harm S ≤ 0.494 / 2 ^ n := by
  have hd : (2 : ℕ) ^ n % 3 ≠ 0 := by
    intro he
    exact (by decide : ¬ (3 : ℕ) ∣ 2)
      (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero he))
  obtain ⟨e,he,hx⟩ := omit_trit a _ hd
  let Q (x : ℕ) := x / 2 ^ n
  have dec (x : ℕ) (hg : x ∈ S) : a + 2 ^ n * Q x = x := by
    rw [← ha x hg]
    exact Nat.mod_add_div _ _
  have hg (x : ℕ) (hs : x ∈ S) :
      Q x ∈ (Ico 16 32).filter (fun j : ℕ => j % 3 ≠ e) := by
    obtain ⟨hl,hu,ht⟩ := h x hs
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    rw [pow_add] at hl
    rw [pow_add, pow_add] at hu
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩, hx _ (by rwa [dec x hs])⟩
    · dsimp only [Q]
      rw [Nat.le_div_iff_mul_le hp, mul_comm]
      exact hl
    · dsimp only [Q]
      rw [Nat.div_lt_iff_lt_mul hp, mul_comm]
      omega
  have inj : Set.InjOn Q S := by
    intro x xh y yh hq
    rw [← dec _ xh, ← dec _ yh, hq]
  calc
    harm S ≤ ∑ x ∈ S, 1 / (Q x : ℝ) / 2 ^ n := by
      refine sum_le_sum fun x hx' => ?_
      have hh := (mem_Ico.mp (mem_filter.mp (hg x hx')).1).1
      have hh' : 0 < Q x := by omega
      rw [div_div, mul_comm (↑(Q x) : ℝ)]
      exact one_div_le_one_div_of_le (by positivity) (by
        exact_mod_cast (show 2 ^ n * Q x ≤ x by have := dec x hx'; omega))
    _ = ∑ j ∈ S.image Q, 1 / (j : ℝ) / 2 ^ n := by rw [sum_image inj]
    _ ≤ ∑ j ∈ (Ico 16 32).filter (fun j : ℕ => j % 3 ≠ e), 1 / (j : ℝ) / 2 ^ n :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg) (by intro j _ _; positivity)
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (high_price he) (by positivity)

end CollatzLocal.Descent.Record
end
