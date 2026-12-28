module
public import D37HeaderLite
public import Level.Five.GateNarrowCompactProof

/-! Partial coverage for the rank-eight price test. The bitset lemmas are
adapted from GateNarrowCompactProof. Its private helper for a single set
bit suffices even when the price applies only to a prescribed class. -/
@[expose] public section
namespace CollatzLocal.CarryCheck.Small
open CollatzLocal.Narrow.Compact CollatzLocal.Fold
variable {v x i d r a b k : ℕ}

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

private theorem price_mono {e : ℕ} (h : d ≤ e) : price d r ≤ price e r := by
  induction r generalizing d e with
  | zero => simp [price]
  | succ r ih =>
    rw [price, price]
    have ht := Nat.sub_le_sub_right h 1
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) ht) (Nat.mul_le_mul_left _ (ih ht))

private theorem value_le {s : List ℕ} (h : Header.valid d s = true) :
    Header.value s ≤ price d s.length := by
  induction s generalizing d with
  | nil => simp [Header.value, price]
  | cons t ts ih =>
    simp only [Header.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht : t ≤ d - 1 := by omega
    rw [Header.value, List.length_cons, price]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) ht)
      (Nat.mul_le_mul_left _ ((ih h.2).trans (price_mono ht)))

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

theorem search_sound (h : (search d r a b k).testBit i = true) :
    ∃ s, Header.valid d s = true ∧ s.length = r ∧
      a * Header.value s ≡ i [MOD Q] ∧ a * Header.value s ≤ b := by
  induction d generalizing r a b k i with
  | zero =>
    cases r with
    | zero =>
      rw [search, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[], rfl, rfl, by rw [Header.value, mul_zero, h], by simp [Header.value]⟩
    | succ r => simp [search] at h
  | succ d ih =>
    cases r with
    | zero =>
      rw [search, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[], rfl, rfl, by rw [Header.value, mul_zero, h], by simp [Header.value]⟩
    | succ r =>
      rw [search] at h
      split at h
      · rename_i hp
        obtain ⟨s, hs, hr, hm⟩ := unrestricted_sound h
        have hl := value_le hs
        rw [hr] at hl
        exact ⟨s, hs, hr, hm, (Nat.mul_le_mul_left a hl).trans hp⟩
      · dsimp only at h
        split at h
        · obtain ⟨s, hs, hr, hm, hb⟩ := ih h
          exact ⟨s, weaken hs, hr, hm, hb⟩
        · rename_i ht
          rw [Nat.testBit_or, Bool.or_eq_true] at h
          rcases h with h | h
          · obtain ⟨s, hs, hr, hm, hb⟩ := ih h
            exact ⟨s, weaken hs, hr, hm, hb⟩
          · obtain ⟨j, hj, hv⟩ := rotated h
            obtain ⟨s, hs, hr, hm, hb⟩ := ih hj
            refine ⟨d :: s, by simp [Header.valid, hs], by simp [hr], ?_⟩
            rw [Header.value, mul_add, ← mul_assoc]
            exact ⟨(hm.add_left _).trans hv, by omega⟩


#print axioms search_sound
end CollatzLocal.CarryCheck.Small
end
