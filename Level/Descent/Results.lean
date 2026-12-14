module

public import Level.Descent.Thresholds.Audit
public import Level.Descent.Thresholds.Visits
public import Level.Descent.Landings.MeetingLaw
public import Level.Descent.Landings.Average
public import Level.Descent.Paths.Results
public import Level.Descent.Times.Results
public import Mathlib.Data.Nat.Log

/-!
# First visits below a threshold for the ordinary Collatz map

The statements here expand the membership conditions. A trajectory
includes its initial value. Two trajectories can meet at different times.
-/

@[expose] public section
namespace CollatzLocal.Descent
open Finset Filter Topology

private theorem combine_powers {b r k c x : ℕ}
    (hb : b ≤ (2 * r) ^ k) (hc : r * c ≤ 2 ^ 40 * x) :
    b * c ^ k ≤ (2 ^ 41 * x) ^ k := by
  refine (Nat.mul_le_mul_right _ hb).trans ?_
  rw [← mul_pow, mul_assoc]
  apply Nat.pow_le_pow_left
  exact (Nat.mul_le_mul_left 2 hc).trans (by rw [← mul_assoc, mul_comm 2, ← pow_succ])

open Classical in
/-- For every sample size and every integer height, count the orbits that
never reach that height or lower. Both the count and the bound are integral. -/
theorem fixed_cutoff (X B : ℕ) :
    (B + 1) * (#{n ∈ range X | 0 < n ∧ ∀ i : ℕ, B < collatz^[i] n}) ^ 312 ≤
      (2 ^ 41 * X) ^ 312 := by
  let j := Nat.log 2 (B + 1) / 312
  have hlo : 2 ^ (312 * j) ≤ B + 1 :=
    (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.mul_div_le _ _)).trans
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero B))
  have hhi : B + 1 ≤ (2 * 2 ^ j) ^ 312 := by
    rw [mul_comm 2, ← pow_succ, ← pow_mul]
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (B + 1)).le.trans ?_
    apply Nat.pow_le_pow_right (by decide)
    dsimp [j]
    omega
  let S := (range X).filter fun n ↦ 0 < n ∧ ∀ i : ℕ, B < collatz^[i] n
  have h : 2 ^ j * S.card ≤ 2 ^ 40 * X := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (controlled_descent j X)
    intro n hn
    obtain ⟨hx, hn, hstay⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hx, hn, ?_⟩
    rintro ⟨i, hi, _⟩
    exact (Nat.not_le_of_lt hi) (hlo.trans (hstay i))
  exact combine_powers hhi h

open Classical in
/-- First visit to the integers at most B, on every fixed progression. -/
theorem first_landing (B b : ℕ) (hb : b ≤ B) :
    ∃ p : ℝ, (∀ u r : ℕ, 0 < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        collatz^[t] (u*i+r) = b ∧ ∀ j < t, B < collatz^[j] (u*i+r)}) : ℝ) / N)
        atTop (𝓝 p)) ∧
      (0 < p ↔ B < 2 * b ∧ ¬3 ∣ b) ∧
      (B < 2 * b → ¬3 ∣ b →
        1 ≤ ((2 ^ (3746232315 : ℕ) * (22 * b) : ℕ) : ℝ) * p) :=
  Ceiling.first_entry_density hb

open Classical in
/-- Meeting a specified trajectory before falling below M. -/
theorem meet_above (x M : ℕ) (hx : 0 < x) (h : ∀ j : ℕ, M ≤ collatz^[j] x) :
    ∃ p : ℝ, (∀ u r : ℕ, 0 < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N |
        (∀ j : ℕ, M ≤ collatz^[j] (u*i+r)) ∧
        ∃ j k : ℕ, collatz^[j] (u*i+r) = collatz^[k] x}) : ℝ) / N)
        atTop (𝓝 p)) ∧ 0 < p ∧
      1 ≤ ((2 ^ (3746232315 : ℕ) * ((3*x+1)/2) : ℕ) : ℝ) * p := by
  obtain ⟨p, hp, hpos, hbound⟩ := Ceiling.meeting_density hx h
  refine ⟨p, ?_, hpos, ?_⟩
  · intro u r hu
    refine (hp u r hu).congr' (Eventually.of_forall fun N => ?_)
    congr 3
    exact filter_congr (fun _ _ => Iff.rfl)
  · unfold Ceiling.rim at hbound
    exact hbound

#print collatz
#check Record.visits_386
#check Record.visits_565
#check Record.ordinary_433
#check Record.ordinary_640
#check fixed_cutoff
#check first_landing
#check meet_above
#check Ceiling.cost_of_escape
#check Ceiling.fixed_iff_average

#print axioms Record.visits_386
#print axioms Record.improved_416
#print axioms Record.improved_433
#print axioms Record.improved_448
#print axioms Record.improved_480
#print axioms Record.visits_512
#print axioms Record.visits_565
#print axioms Record.improved_576
#print axioms Record.visits_640
#print axioms Record.below_416
#print axioms Record.ordinary_433
#print axioms Record.below_448
#print axioms Record.below_480
#print axioms Record.below_512
#print axioms Record.below_576
#print axioms Record.ordinary_640
#print axioms fixed_cutoff
#print axioms deadline_transition
#print axioms time_limits_free
#print axioms paired_first_times
#print axioms Record.reaches_one_test
#print axioms Record.sufficient_weight
#print axioms first_landing
#print axioms meet_above
#print axioms Ceiling.common_point
#print axioms Ceiling.cost_of_escape
#print axioms Ceiling.repeats_of_small_means
#print axioms Ceiling.fixed_iff_average
#print axioms Ceiling.fixed_ceiling
#print axioms Narrow.eventual_density
#print axioms controlled_descent
#print axioms ordinary_profile
#print axioms first_descent
#print axioms fast_minimum

end CollatzLocal.Descent
end
