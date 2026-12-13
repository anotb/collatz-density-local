module

public import Level.Family.SproutLand

/-!
# A fourth-power lower bound in every sufficiently large band

At a node the four ordered inverse exponents are at most 6, 8, 12
and 14. Shares 46, 32, 16 and 11 percent pay for their respective
growth factors to the fourth power. Since the shares sum to more
than one, at least one branch meets its share bound. Near the top
of the tree the first one, two or three branches already suffice.
-/

@[expose] public section
namespace CollatzLocal.Sprout

open Finset CollatzLocal.Five

private theorem pay {C x y e f w a b : ℕ} (s : Step x e y) (he : e ≤ f)
    (hw : 2 ^ f * w ^ 4 ≤ 3 * 100 ^ 4) (h : 100 * a ≤ w * b) :
    C * y * a ^ 4 ≤ C * x * b ^ 4 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3 * 100 ^ 4)
  calc
    _ = C * (3 * y) * (100 * a) ^ 4 := by ring
    _ ≤ C * (2 ^ f * x) * (w * b) ^ 4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (s.upper he)) (Nat.pow_le_pow_left h 4)
    _ = 2 ^ f * w ^ 4 * (C * x * b ^ 4) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hw

private theorem stop {N x c d : ℕ} (hc : d ≤ c) (hN : N ≤ 2 ^ 16 * d ^ 4 * x) :
    N ≤ 2 ^ 16 * x * c ^ 4 :=
  hN.trans ((show 2 ^ 16 * d ^ 4 * x = 2 ^ 16 * x * d ^ 4 by ring).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 4)))

private theorem tree (N l : ℕ) :
    ∀ x : ℕ, N ≤ x + l → Fast x → ¬ 3 ∣ x → 2 ^ 9 * x ≤ N →
      N ≤ 2 ^ 16 * x * (branch N x).card ^ 4 := by
  induction l with
  | zero =>
    intro x hl hx _ hN
    have := hx.1.pos
    omega
  | succ l ih =>
    intro x hl hx hu hN
    by_cases h₁ : N ≤ 2 ^ 16 * x
    · exact stop (d := 1) (branch_pos hx hu hN) (by simpa using h₁)
    obtain ⟨e, f, a, b, ha, hb, he, hef, hf, _, hd⟩ := fork hu
    have h3 := ha.large
    have hcard := four_count N hx.1 ha hb ha.shift hb.shift hef (by omega) (by omega)
    have hpa := branch_pos (N := N) (hx.advance ha) (by omega)
      (by have := ha.upper he; omega)
    have hpb := branch_pos (N := N) (hx.advance hb) (by omega)
      (by have := hb.upper hf; omega)
    by_cases h₂ : N ≤ 2 ^ 16 * 2 ^ 4 * x
    · exact stop (d := 2) (by omega) h₂
    have hpc := branch_pos (N := N) (hx.advance ha.shift) (by omega)
      (by have := ha.shift.upper (show e + 6 ≤ 12 by omega); omega)
    by_cases h₃ : N ≤ 2 ^ 16 * 3 ^ 4 * x
    · exact stop (d := 3) (by omega) h₃
    have child {y i : ℕ} (s : Step x i y) (hi : i ≤ 14) (hy : ¬ 3 ∣ y) :
        N ≤ 2 ^ 16 * y * (branch N y).card ^ 4 := by
      have := s.grows hx.1.pos
      have := s.upper hi
      exact ih y (by omega) (hx.advance s) hy (by omega)
    have share :
        100 * (branch N a).card ≤ 46 * (branch N x).card ∨
        100 * (branch N b).card ≤ 32 * (branch N x).card ∨
        100 * (branch N (64 * a + 21)).card ≤ 16 * (branch N x).card ∨
        100 * (branch N (64 * b + 21)).card ≤ 11 * (branch N x).card := by omega
    rcases share with h | h | h | h
    · exact (child ha (by omega) (by omega)).trans (pay ha he (w := 46) (by decide) h)
    · exact (child hb (by omega) (by omega)).trans (pay hb hf (w := 32) (by decide) h)
    · exact (child ha.shift (by omega) (by omega)).trans
        (pay ha.shift (show e + 6 ≤ 12 by omega) (w := 16) (by decide) h)
    · exact (child hb.shift (by omega) (by omega)).trans
        (pay hb.shift (show f + 6 ≤ 14 by omega) (w := 11) (by decide) h)

theorem branch_bound {N x : ℕ} (hx : Fast x) (hu : ¬ 3 ∣ x) (hN : 2 ^ 9 * x ≤ N) :
    N ≤ 2 ^ 16 * x * (branch N x).card ^ 4 :=
  tree N N x (by omega) hx hu hN

/-- The increasing tree starts at 1. The admissible children automatically
exclude the fixed inverse step at the root. -/
theorem power_low (N : ℕ) (h : 2 ^ 9 ≤ N) :
    N ≤ 2 ^ 16 * (clockBand N).card ^ 4 := by
  have ht := branch_bound (N := N) fast_one (by decide) (by simpa using h)
  rw [mul_one] at ht
  exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (branch_subset N 1)) 4))

theorem power (N : ℕ) (h : 2 ^ 64 ≤ N) :
    N ≤ 2 ^ 64 * (clockBand N).card ^ 4 :=
  (power_low N (le_trans (by decide) h)).trans (Nat.mul_le_mul_right _ (by decide))

end CollatzLocal.Sprout
end
