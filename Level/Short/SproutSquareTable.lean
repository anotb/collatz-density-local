module

public import Level.Short.SproutSquareClock

/-!
# A finite certificate for square-root growth

The four direct letters use exponents 2 through 13. A direct letter
may also start a pair ending in exponent 1. The first three ternary
digits determine the parent weight, and five digits suffice to check
all child weights including the two-letter contributions.
-/

@[expose] public section
namespace CollatzLocal.Sprout.Square

def table : ℕ → ℕ
  | 1 => 64
  | 2 => 53
  | 4 => 64
  | 5 => 60
  | 7 => 46
  | 8 => 30
  | 10 => 64
  | 11 => 64
  | 13 => 51
  | 14 => 64
  | 16 => 42
  | 17 => 32
  | 19 => 64
  | 20 => 60
  | 22 => 64
  | 23 => 64
  | 25 => 48
  | 26 => 34
  | _ => 0

def weight (x : ℕ) : ℕ := table (x % 27)

/-- Thousandths of the inverse square root of the growth factor. -/
def single : ℕ → ℕ
  | 2 => 866
  | 3 => 612
  | 4 => 433
  | 5 => 306
  | 6 => 216
  | 7 => 153
  | 8 => 108
  | 9 => 76
  | 10 => 54
  | 11 => 38
  | 12 => 27
  | 13 => 19
  | _ => 0

def double : ℕ → ℕ
  | 3 => 750
  | 4 => 530
  | 5 => 375
  | 6 => 265
  | 7 => 187
  | 8 => 132
  | 9 => 93
  | 10 => 66
  | 11 => 46
  | 12 => 33
  | 13 => 23
  | _ => 0

def fee (e y : ℕ) : ℕ :=
  single e * weight y + if Extra e y then double e * weight (2 * y / 3) else 0

private def exponents : ℕ → ℕ × ℕ
  | 1 => (2, 4)
  | 2 => (3, 7)
  | 4 => (2, 6)
  | 5 => (3, 5)
  | 7 => (4, 6)
  | _ => (5, 7)

theorem weight_bounds {x : ℕ} (hx : ¬ 3 ∣ x) : 0 < weight x ∧ weight x ≤ 64 := by
  have h : ∀ i : Fin 27, ¬ 3 ∣ i.val → 0 < table i.val ∧ table i.val ≤ 64 := by
    decide +kernel
  exact h ⟨x % 27, Nat.mod_lt _ (by decide)⟩ (show ¬ 3 ∣ x % 27 by omega)

theorem rate_bounds {e : ℕ} (he : 2 ≤ e) (he' : e ≤ 13) :
    2 ^ e * (single e) ^ 2 ≤ 3 * 1000 ^ 2 ∧
    2 ^ (e + 1) * (double e) ^ 2 ≤ 9 * 1000 ^ 2 := by
  have h : ∀ i : Fin 14, 2 ≤ i.val →
      2 ^ i.val * (single i.val) ^ 2 ≤ 3 * 1000 ^ 2 ∧
      2 ^ (i.val + 1) * (double i.val) ^ 2 ≤ 9 * 1000 ^ 2 := by
    decide +kernel
  exact h ⟨e, by omega⟩ he

private def slot (x e : ℕ) : ℕ := fee e (2 ^ e * x % 243 / 3)

private theorem slot_fee {x e y : ℕ} (s : Letter x e y) :
    slot (x % 243) e = fee e y := by
  have h : (3 * y + 1) % 243 / 3 = y % 81 := by
    rw [show 243 = 3 * 81 by decide, Nat.mod_mul_right_div_self,
      show (3 * y + 1) / 3 = y by omega]
  rw [slot, Nat.mul_mod_mod, ← s.eqn, h]
  have he : Extra e (y % 81) ↔ Extra e y := by
    unfold Extra
    omega
  unfold fee weight
  rw [if_congr he rfl rfl, show y % 81 % 27 = y % 27 by omega,
    show 2 * (y % 81) / 3 % 27 = 2 * y / 3 % 27 by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
        show 3 * 27 = 81 by decide, Nat.mul_mod_mod]]

private theorem check : ∀ i : Fin 243, ¬ 3 ∣ i.val →
    let e := (exponents (i.val % 9)).1
    let f := (exponents (i.val % 9)).2
    2 ≤ e ∧ e < f ∧ f ≤ 7 ∧
      (2 ^ e * i.val % 9 = 4 ∨ 2 ^ e * i.val % 9 = 7) ∧
      (2 ^ f * i.val % 9 = 4 ∨ 2 ^ f * i.val % 9 = 7) ∧
      1000 * weight i.val ≤ slot i.val e + slot i.val f +
        slot i.val (e + 6) + slot i.val (f + 6) := by
  decide +kernel

theorem Letter.shift {x e y : ℕ} (s : Letter x e y) : Letter x (e + 6) (64 * y + 21) := by
  refine ⟨by omega, ?_⟩
  rw [pow_add, mul_right_comm, ← s.eqn]
  ring

theorem weighted_fork {x : ℕ} (hx : ¬ 3 ∣ x) :
    ∃ e f a b : ℕ, Letter x e a ∧ Letter x f b ∧ e < f ∧ f ≤ 7 ∧
      ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧
      1000 * weight x ≤ fee e a + fee f b +
        fee (e + 6) (64 * a + 21) + fee (f + 6) (64 * b + 21) := by
  let i : Fin 243 := ⟨x % 243, Nat.mod_lt _ (by decide)⟩
  let e := (exponents (i.val % 9)).1
  let f := (exponents (i.val % 9)).2
  obtain ⟨he, hef, hf7, ha, hb, hs⟩ := check i (by change ¬ 3 ∣ x % 243; omega)
  have hm (d : ℕ) : 2 ^ d * i.val % 9 = 2 ^ d * x % 9 := by
    have hi : i.val % 9 = x % 9 := by change x % 243 % 9 = x % 9; omega
    rw [Nat.mul_mod (2 ^ d) i.val, Nat.mul_mod (2 ^ d) x, hi]
  change 2 ^ e * i.val % 9 = 4 ∨ 2 ^ e * i.val % 9 = 7 at ha
  change 2 ^ f * i.val % 9 = 4 ∨ 2 ^ f * i.val % 9 = 7 at hb
  rw [hm] at ha hb
  have sa : Letter x e (2 ^ e * x / 3) := ⟨he, by omega⟩
  have sb : Letter x f (2 ^ f * x / 3) := ⟨he.trans hef.le, by omega⟩
  refine ⟨e, f, _, _, sa, sb, hef, hf7, by omega, by omega, ?_⟩
  have hi : weight i.val = weight x := by
    unfold weight
    rw [show i.val % 27 = x % 27 by change x % 243 % 27 = x % 27; omega]
  change 1000 * weight i.val ≤ slot (x % 243) e + slot (x % 243) f +
    slot (x % 243) (e + 6) + slot (x % 243) (f + 6) at hs
  rwa [hi, slot_fee sa, slot_fee sb, slot_fee sa.shift, slot_fee sb.shift] at hs

end CollatzLocal.Sprout.Square
end
