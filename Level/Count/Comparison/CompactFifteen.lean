module

public import Level.Count.Comparison.CompactProof

/-!
# The two unit classes at fifteen trits

The highest mark determines the residue modulo three.  After this term
is removed, the remaining three marks can be tested with the original
fourteen-trit masks, separately for the two possible unit classes.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact
open CollatzLocal.Fold

variable {v x i d r a u : ℕ}

private theorem rotated (h : (rotate v x).testBit i = true) :
    ∃ j, x.testBit j = true ∧ v + j ≡ i [MOD Q] := by
  simp only [rotate, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    Nat.testBit_shiftLeft, decide_eq_true_eq, Nat.testBit_shiftRight] at h
  rcases h with h | h
  · refine ⟨_, h.1.2, ((Nat.mod_modEq v Q).symm.add_right _).trans ?_⟩
    rw [Nat.add_sub_of_le h.1.1]
  · refine ⟨_, h, ((Nat.mod_modEq v Q).symm.add_right _).trans ?_⟩
    rw [← add_assoc, Nat.add_sub_of_le (Nat.mod_lt v (by decide : 0 < Q)).le,
      Nat.modulus_add_modEq_iff]

private theorem weaken {s : List ℕ} (h : Header.valid d s = true) :
    Header.valid (d + 1) s = true := by
  cases s with
  | nil => rfl
  | cons t ts =>
    simp only [Header.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Nat.lt_succ_of_lt h.1, h.2⟩

private theorem unrestricted_sound (h : (unrestricted d r a).testBit i = true) :
    ∃ s, Header.valid d s = true ∧ s.length = r ∧ a * Header.value s ≡ i [MOD Q] := by
  induction d generalizing r a i with
  | zero =>
    cases r with
    | zero =>
      rw [unrestricted, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[], rfl, rfl, by rw [Header.value, mul_zero, h]⟩
    | succ r => simp [unrestricted] at h
  | succ d ih =>
    cases r with
    | zero =>
      rw [unrestricted, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[], rfl, rfl, by rw [Header.value, mul_zero, h]⟩
    | succ r =>
      rw [unrestricted, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨s, hs, hr, hm⟩ := ih h
        exact ⟨s, weaken hs, hr, hm⟩
      · obtain ⟨j, hj, hv⟩ := rotated h
        obtain ⟨s, hs, hr, hm⟩ := ih hj
        refine ⟨d :: s, by simp [Header.valid, hs], by simp [hr], ?_⟩
        rw [Header.value, mul_add, ← mul_assoc]
        exact (hm.add_left _).trans hv

private def zone (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 =>
    zone u d |||
      (if 2 ^ d % 3 = u then rotate (2 ^ d / 3) (unrestricted d 3 1) else 0)

private theorem zone_sound (h : (zone u d).testBit i = true) :
    ∃ s, Header.valid d s = true ∧ s.length = 4 ∧ Header.value s ≡ u + 3 * i [MOD 3 ^ 15] := by
  induction d with
  | zero => simp [zone] at h
  | succ d ih =>
    rw [zone, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨s, hs, hr, hm⟩ := ih h
      exact ⟨s, weaken hs, hr, hm⟩
    split at h
    · rename_i hh
      obtain ⟨j, hj, hv⟩ := rotated h
      obtain ⟨s, hs, hr, hm⟩ := unrestricted_sound hj
      rw [one_mul] at hm
      refine ⟨d :: s, by simp [Header.valid, hs], by simp [hr], ?_⟩
      have hd : 2 ^ d = u + 3 * (2 ^ d / 3) := by rw [← hh, Nat.mod_add_div]
      rw [Header.value, hd, add_assoc, ← mul_add, show (3 : ℕ) ^ 15 = 3 * Q by decide]
      exact (((hm.add_left _).trans hv).mul_left' _).add_left _
    · simp at h

set_option maxRecDepth 16384 in
private theorem one : zone 1 250 = (1 <<< Q) - 1 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem two : zone 2 250 = (1 <<< Q) - 1 := by decide +kernel

theorem full250 : Header.Full 250 4 15 := by
  intro x hx
  have hu : x % 3 ≠ 0 := fun hz => hx (Nat.dvd_of_mod_eq_zero hz)
  have hu' : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hb : zone (x % 3) 250 = (1 <<< Q) - 1 := by
    rcases hu' with h | h
    · rw [h]; exact one
    · rw [h]; exact two
  have hi : (zone (x % 3) 250).testBit (x / 3 % Q) = true := by
    rw [hb, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨s, hs, hr, hm⟩ := zone_sound hi
  have hw := Header.realize_list s hs 15
  rw [hr] at hw
  refine hw.congr (hm.trans ?_)
  rw [show (3 : ℕ) ^ 15 = 3 * Q by decide]
  have hd := ((Nat.mod_modEq (x / 3) Q).mul_left' 3).add_left (x % 3)
  rw [Nat.mod_add_div] at hd
  exact hd

end CollatzLocal.Narrow.Compact
end
