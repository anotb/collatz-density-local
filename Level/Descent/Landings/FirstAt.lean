module

public import Level.Descent.Landings.Meeting
import CollatzPosDens.Maps.CollatzOfInverse

/-!
# The first ordinary value at or below a threshold

Read each odd update as one tripling step followed by all its halvings.
The extra intermediate states cannot lower the previous threshold.
-/

@[expose] public section
namespace CollatzLocal.Ceiling
open CollatzPosDens CollatzPosDens.Level.FixedTime Passage Gate Finset
variable {B b n t i y z : ℕ}

def FirstAt (B b n t : ℕ) : Prop :=
  collatz^[t] n = b ∧ ∀ j < t, B < collatz^[j] n

def FastAt (B b n : ℕ) : Prop :=
  ∃ t : ℕ, FirstAt B b n t ∧ t ≤ ⌊(10.42818 : ℝ) * Real.log ((n : ℝ) / b)⌋₊

theorem FirstAt.start (h : FirstAt B b n t) (hb : b ≤ B) : b ≤ n := by
  cases t with
  | zero => exact le_of_eq h.1.symm
  | succ t => exact hb.trans (h.2 0 (Nat.succ_pos _)).le

theorem FirstAt.prepend (h : FirstAt B b (collatz n) t) (hn : B < n) :
    FirstAt B b n (t+1) := by
  refine ⟨by rw [Function.iterate_succ_apply]; exact h.1, ?_⟩
  rintro (_|j) hj
  · exact hn
  rw [Function.iterate_succ_apply]
  exact h.2 j (Nat.lt_of_succ_lt_succ hj)

theorem FirstAt.halves (h : FirstAt B b n t) (hB : B < 2 * n) (k : ℕ) :
    FirstAt B b (2 ^ k * n) (t+k) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    apply FirstAt.prepend
    · rwa [CollatzPosDens.collatz_two_mul]
    · exact hB.trans_le (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)))

theorem first_of_accel (hb : Odd b) (hn : Odd n)
    (hh : collatzAccel^[i] n = b) (hg : ∀ j < i, b < collatzAccel^[j] n) :
    ∃ t, FirstAt b b n t := by
  induction i generalizing n with
  | zero => exact ⟨0, hh, fun j h => (Nat.not_lt_zero j h).elim⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hh
    obtain ⟨t, ht⟩ := ih (odd_collatzAccel n) hh fun j hj => by
      rw [← Function.iterate_succ_apply]
      exact hg (j+1) (Nat.succ_lt_succ hj)
    have h := ht.start le_rfl
    have hb' := hb.pos
    refine ⟨t + padicValNat 2 (3*n+1) + 1, FirstAt.prepend ?_ (hg 0 (Nat.succ_pos _))⟩
    have hz := ht.halves (by omega) (padicValNat 2 (3*n+1))
    rw [two_pow_mul_collatzAccel] at hz
    rw [collatz_of_odd hn]
    exact hz

theorem fast_of_entry (hb : Odd b) (hn : Odd n) (h : Enters b b n) : FastAt b b n := by
  obtain ⟨i, hi, hg, _⟩ := h.1
  obtain ⟨t, ht⟩ := first_of_accel hb hn hi hg
  obtain ⟨k, hk, he⟩ := h.2
  refine ⟨t, ht, le_trans ?_ hk⟩
  apply le_of_not_gt
  intro hlt
  exact (ht.2 k hlt).ne he.symm

theorem FirstAt.join (ha : FirstAt z z n i) (hb : FirstAt B b z t) (hz : B < z) :
    FirstAt B b n (t+i) := by
  refine ⟨by rw [Function.iterate_add_apply, ha.1, hb.1], fun j hj => ?_⟩
  rcases lt_or_ge j i with h | h
  · exact hz.trans (ha.2 j h)
  rw [← Nat.sub_add_cancel h, Function.iterate_add_apply, ha.1]
  exact hb.2 _ (by omega)

theorem FirstAt.le_step (h : FirstAt B b n t) (hb : b ≤ B)
    (h' : collatz^[i] n = b) : t ≤ i := by
  apply le_of_not_gt
  intro hi
  exact (h.2 i hi).not_ge (h'.le.trans hb)

end CollatzLocal.Ceiling
end
