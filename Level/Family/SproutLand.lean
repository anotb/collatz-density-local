module

public import Level.Family.SproutBranch
public import Level.Family.SproutFork

/-!
# Two letters into the open band

Choose the first E for which 2^E x reaches 4N. Splitting E into
two legal exponents e and f gives an odd start b satisfying
2^E x = 9b + 2^f + 3. The correction costs strictly less than
a quarter of the scaled target, giving the strict lower endpoint.
-/

@[expose] public section
namespace CollatzLocal.Sprout

open Finset CollatzLocal.Five

variable {x N : ℕ}

private theorem scale (hx : 0 < x) (hN : 2 ^ 9 * x ≤ N) :
    ∃ E : ℕ, 11 ≤ E ∧ 4 * N ≤ 2 ^ E * x ∧ 2 ^ E * x < 8 * N := by
  have hex : ∃ E : ℕ, 4 * N ≤ 2 ^ E * x :=
    ⟨4 * N, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hx)⟩
  let E := Nat.find hex
  have hl : 4 * N ≤ 2 ^ E * x := Nat.find_spec hex
  have he : 11 ≤ E := by
    by_contra! h
    have hu : 2 ^ E * x ≤ 2 ^ 10 * x :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    omega
  have hp : 2 ^ (E - 1) * x < 4 * N :=
    lt_of_not_ge (Nat.find_min hex (show E - 1 < E by omega))
  have hd : 2 ^ E * x = 2 * (2 ^ (E - 1) * x) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact ⟨E, he, hl, by omega⟩

private theorem inside {a b e f : ℕ} (hx : 0 < x) (ha : Step x e a) (hb : Step a f b)
    (hl : 4 * N ≤ 2 ^ (e + f) * x) (hu : 2 ^ (e + f) * x < 8 * N) :
    N < 3 * b ∧ b < N := by
  have he : 2 ^ (e + f) * x = 9 * b + 2 ^ f + 3 := by
    rw [pow_add, mul_comm (2 ^ e), mul_assoc, ← ha.eqn, mul_add, mul_one,
      mul_left_comm (2 ^ f), ← hb.eqn]
    ring
  have h₁ : 8 * 2 ^ f ≤ 2 ^ (e + f) * x := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) ha.large)).trans
      (Nat.le_mul_of_pos_right _ hx)
  have h₂ : 8 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide : 0 < 2) hb.large
  omega

/-- Every unit node sufficiently far below N contributes at least one
start in the band, exactly two accelerated steps above the node. -/
theorem land (hx : Fast x) (hu : ¬ 3 ∣ x) (hN : 2 ^ 9 * x ≤ N) :
    ∃ b ∈ clockBand N, Hit x b 2 := by
  obtain ⟨E, hE, hl, hh⟩ := scale hx.1.pos hN
  obtain ⟨e, f, a, b, rfl, ha, hb⟩ := two_letters hu hE
  obtain ⟨h₁, h₂⟩ := inside hx.1.pos ha hb hl hh
  exact ⟨b, ((hx.advance ha).advance hb).mem_band h₁ h₂,
    ((Hit.self b).extend hb ha.odd).extend ha hx.1⟩

theorem branch_pos (hx : Fast x) (hu : ¬ 3 ∣ x) (hN : 2 ^ 9 * x ≤ N) :
    0 < (branch N x).card := by
  obtain ⟨b, hb, h⟩ := land hx hu hN
  exact card_pos.mpr ⟨b, mem_branch.mpr ⟨hb, 2, h⟩⟩

end CollatzLocal.Sprout
end
