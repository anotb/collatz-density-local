module

public import Level.Count.Tree.Survivors

/-!
# Thinning with a three-quarter loss budget

The two bad classes can each cost three eighths of the initial
population. Taking sixteenth powers keeps the rounding loss below
one hundredth of a bit at depth 11,315.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset

private theorem thin_price {a b d e m l D : ℕ} (hd : 0 < d) (he : 0 < e)
    (heq : 65536 = d * e)
    (h : a ^ 65536 * 2 ^ D ≤ b ^ 65536)
    (ht : (2 * b) ^ d ≤ 3 ^ d * 2 ^ m) (hl : m * e ≤ l * 65536 + D) :
    2 * a ≤ 3 * 2 ^ l := by
  rw [heq] at h hl
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos hd he).ne').mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  calc
    _ = 2 ^ (d * e) * (a ^ (d * e) * 2 ^ D) := by rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ (d * e) * b ^ (d * e) := Nat.mul_le_mul_left _ h
    _ = ((2 * b) ^ d) ^ e := by rw [← mul_pow, pow_mul]
    _ ≤ (3 ^ d * 2 ^ m) ^ e := Nat.pow_le_pow_left ht _
    _ = 3 ^ (d * e) * 2 ^ (m * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 3 ^ (d * e) * 2 ^ (l * (d * e) + D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)
    _ = _ := by rw [mul_pow (3 : ℕ), ← pow_mul (2 : ℕ), mul_assoc, pow_add]

private theorem class_price :
    (2 * (3 : ℕ) ^ 11314) ^ 16 ≤ 3 ^ 16 * 2 ^ 286907 := by decide +kernel

private theorem half_cell {F : Finset ℕ} {q R C D L : ℕ}
    (h : Deficit F q R C D) (ht : q + R = 11315)
    (hl : 286907 * 4096 ≤ L * 65536 + D)
    (i : ℕ) (hi : i = 1 ∨ i = 2) :
    2 * bad F q R C i ≤ 3 * 2 ^ L := by
  have hi' := h i hi
  rw [show q + R - 1 = 11314 by omega] at hi'
  exact thin_price (d := 16) (e := 4096) (m := 286907) (b := 3 ^ 11314)
    (by decide) (by decide) (by decide) hi' class_price hl

private theorem four_parts {a b x y t : ℕ}
    (ha : 4 * t ≤ a) (hx : 2 * x ≤ 3 * t) (hy : 2 * y ≤ 3 * t)
    (hh : a ≤ b + x + y) : t ≤ b := by omega

open Classical in
theorem quarter_survives {A F : Finset ℕ} {q R C D L : ℕ} (hq : 0 < q)
    (h : Deficit F q R C D) (ht : q + R = 11315)
    (hl : 286907 * 4096 ≤ L * 65536 + D)
    (hp : 2 ^ (2 + L) ≤ A.card)
    (hm : ∀ x ∈ A, x < 3 ^ 11315 ∧ ¬ 3 ∣ x) :
    2 ^ L ≤ #{x ∈ A | Routed F q R C x} := by
  rw [pow_add] at hp
  exact four_parts (show 4 * 2 ^ L ≤ A.card from hp)
    (half_cell h ht hl 1 (.inl rfl)) (half_cell h ht hl 2 (.inr rfl))
    (discard_bound (F := F) (R := R) (C := C) hq (by rw [ht]; exact hm))

end CollatzLocal.Narrow
end
