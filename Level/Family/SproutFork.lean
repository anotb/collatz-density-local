module

public import Level.Family.SproutStep

/-!
# A pair of inverse letters and their six-step translates

Among exponents 3 through 8, each incoming unit has two letters
leading to distinct units modulo three. The smaller exponent is at
most 6. Both exponents have the same parity, which allows either
parity for the total exponent of two consecutive inverse letters.
-/

@[expose] public section
namespace CollatzLocal.Sprout

variable {x e y : ℕ}

private def exponents : ℕ → ℕ × ℕ
  | 1 => (4, 8)
  | 2 => (3, 7)
  | 4 => (6, 8)
  | 5 => (3, 5)
  | 7 => (4, 6)
  | _ => (5, 7)

private theorem choose_exponents (hx : ¬ 3 ∣ x) :
    ∃ e f : ℕ, 3 ≤ e ∧ e ≤ 6 ∧ e < f ∧ f ≤ 8 ∧ e % 2 = f % 2 ∧
      ((2 ^ e * x % 9 = 4 ∧ 2 ^ f * x % 9 = 7) ∨
       (2 ^ e * x % 9 = 7 ∧ 2 ^ f * x % 9 = 4)) := by
  have check : ∀ i : Fin 9, ¬ 3 ∣ i.val →
      let e := (exponents i.val).1
      let f := (exponents i.val).2
      3 ≤ e ∧ e ≤ 6 ∧ e < f ∧ f ≤ 8 ∧ e % 2 = f % 2 ∧
        ((2 ^ e * i.val % 9 = 4 ∧ 2 ^ f * i.val % 9 = 7) ∨
         (2 ^ e * i.val % 9 = 7 ∧ 2 ^ f * i.val % 9 = 4)) := by
    decide +kernel
  let i : Fin 9 := ⟨x % 9, Nat.mod_lt _ (by decide)⟩
  have hm (d : ℕ) : 2 ^ d * x % 9 = 2 ^ d * i.val % 9 := by
    change 2 ^ d * x % 9 = 2 ^ d * (x % 9) % 9
    rw [Nat.mul_mod (2 ^ d) x, Nat.mul_mod (2 ^ d) (x % 9), Nat.mod_mod]
  refine ⟨(exponents i.val).1, (exponents i.val).2, ?_⟩
  rw [hm (exponents i.val).1, hm (exponents i.val).2]
  exact check i (by change ¬ 3 ∣ x % 9; omega)

theorem fork (hx : ¬ 3 ∣ x) :
    ∃ e f a b : ℕ, Step x e a ∧ Step x f b ∧ e ≤ 6 ∧ e < f ∧ f ≤ 8 ∧ e % 2 = f % 2 ∧
      ((a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1)) := by
  obtain ⟨e, f, he, he6, hef, hf8, hp, hd⟩ := choose_exponents hx
  have ha : 2 ^ e * x % 3 = 1 := by omega
  have hb : 2 ^ f * x % 3 = 1 := by omega
  refine ⟨e, f, _, _, Step.of_mod he ha, Step.of_mod (he.trans hef.le) hb,
    he6, hef, hf8, hp, ?_⟩
  omega

private theorem power_mod_three (i : ℕ) :
    2 ^ i % 3 = if i % 2 = 0 then 1 else 2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ]
    split at ih <;> split <;> omega

/-- A prescribed total of at least eleven halvings always admits a
two-letter ending. The final output need only be odd. -/
theorem two_letters (hx : ¬ 3 ∣ x) {E : ℕ} (hE : 11 ≤ E) :
    ∃ e f a b : ℕ, e + f = E ∧ Step x e a ∧ Step a f b := by
  obtain ⟨e, f, a, b, he, hf, he6, _, hf8, hp, hd⟩ := fork hx
  have hpar : (E - e) % 2 = (E - f) % 2 := by omega
  have hm : 2 ^ (E - e) * a % 3 = 1 ∨ 2 ^ (E - f) * b % 3 = 1 := by
    rw [Nat.mul_mod (2 ^ (E - e)) a, Nat.mul_mod (2 ^ (E - f)) b,
      power_mod_three, power_mod_three, hpar]
    rcases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> split <;> decide
  rcases hm with h | h
  · exact ⟨e, E - e, a, _, by omega, he, Step.of_mod (by omega) h⟩
  · exact ⟨f, E - f, b, _, by omega, hf, Step.of_mod (by omega) h⟩

end CollatzLocal.Sprout
end
