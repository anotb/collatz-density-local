module

public import Level.Count.Lift.Lift

/-!
# Counting the surviving leaves

The two leading digits are charged separately. A square comparison
keeps the fractional bit in the size of a digit.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset

variable {A F : Finset ℕ} {q R C B : ℕ}

private theorem bad_bound_aux {n l e D m : ℕ} (he : 0 < e)
    (heq : 65536 = 2 * e)
    (hsmall : B ^ 65536 * 2 ^ D ≤ (3 ^ n) ^ 65536)
    (hpow : 3 ^ (n * 2) ≤ 2 ^ m)
    (hfit : m * e ≤ l * 65536 + D) :
    B ≤ 2 ^ l := by
  rw [heq] at hsmall hfit
  apply (Nat.pow_le_pow_iff_left (by omega : 2 * e ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  have ht : (3 ^ n) ^ (2 * e) ≤ 2 ^ (m * e) := by
    rw [pow_mul (3 ^ n : ℕ), ← pow_mul (3 : ℕ), pow_mul (2 : ℕ) m]
    exact Nat.pow_le_pow_left hpow _
  rw [← pow_mul (2 : ℕ), ← pow_add]
  exact hsmall.trans (ht.trans (Nat.pow_le_pow_right (by decide) hfit))

private theorem trit_size : (3 : ℕ) ^ (11314 * 2) ≤ 2 ^ 35865 := by decide +kernel

theorem bad_bound {D L : ℕ} (h : Deficit F q R C D)
    (hh : q + R - 1 = 11314) (hm : 35865 * 32768 ≤ L * 65536 + D)
    (i : ℕ) (hi : i = 1 ∨ i = 2) :
    bad F q R C i ≤ 2 ^ L := by
  have hq := h i hi
  rw [hh] at hq
  exact bad_bound_aux (e := 32768) (l := L) (n := 11314) (m := 35865)
    (D := D) (by decide) (by decide) hq trit_size hm

/-- Divide by three on one digit. Distinct failed leaves in that digit
give distinct indices in the set counted by `bad`. -/
private theorem failed_in_digit {i : ℕ} (hq : 0 < q)
    (hm : ∀ x ∈ A, x < 3 ^ (q + R) ∧ x % 3 = i ∧ ¬ Routed F q R C x) :
    A.card ≤ bad F q R C i := by
  classical
  unfold bad
  apply card_le_card_of_injOn (fun x => x / 3)
  · intro x hx
    obtain ⟨hb, hd, hr⟩ := hm x hx
    have hp : 3 ^ (q + R) = 3 * 3 ^ (q + R - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q + R), pow_succ']
    rw [hp] at hb
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · change x / 3 < _
      omega
    · rwa [show i + 3 * (x / 3) = x by omega]
  · intro x hx y hy h
    change x / 3 = y / 3 at h
    have h₁ := (hm x hx).2.1
    have h₂ := (hm y hy).2.1
    omega

open Classical in
/-- If all candidates share a digit, only that digit's deficit is charged. -/
theorem discard_digit {i : ℕ} (hq : 0 < q)
    (hm : ∀ x ∈ A, x < 3 ^ (q + R) ∧ x % 3 = i) :
    A.card ≤ #{x ∈ A | Routed F q R C x} + bad F q R C i := by
  have h := card_filter_add_card_filter_not (s := A) (Routed F q R C)
  refine h.symm.le.trans ?_
  exact Nat.add_le_add_left (failed_in_digit hq fun x hx => by
    obtain ⟨ha, hr⟩ := mem_filter.mp hx
    exact ⟨(hm x ha).1, (hm x ha).2, hr⟩) _

open Classical in
theorem discard_bound (hq : 0 < q)
    (hm : ∀ x ∈ A, x < 3 ^ (q + R) ∧ ¬ 3 ∣ x) :
    A.card ≤ #{x ∈ A | Routed F q R C x} + bad F q R C 1 + bad F q R C 2 := by
  let B := {x ∈ A | ¬ Routed F q R C x}
  rw [Nat.add_assoc]
  refine (card_filter_add_card_filter_not (s := A) (Routed F q R C)).symm.le.trans
    (Nat.add_le_add_left ?_ _)
  rw [← card_filter_add_card_filter_not (s := B) (fun x => x % 3 = 1)]
  apply Nat.add_le_add
  · apply failed_in_digit hq
    intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨ha, hr⟩ := mem_filter.mp hx
    exact ⟨(hm x ha).1, hd, hr⟩
  · apply failed_in_digit hq
    intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨ha, hr⟩ := mem_filter.mp hx
    obtain ⟨hb, hu⟩ := hm x ha
    rw [Nat.dvd_iff_mod_eq_zero] at hu
    exact ⟨hb, by omega, hr⟩

private theorem enough_survive {b u v w z : ℕ} (ha : 4 * b ≤ w)
    (hu : u ≤ b) (hv : v ≤ b) (hz : w ≤ z + u + v) : b ≤ z := by omega

open Classical in
theorem survivors {D L : ℕ} (h : Deficit F q R C D)
    (hq : 0 < q) (ht : q + R = 11315)
    (he : 35865 * 32768 ≤ L * 65536 + D)
    (hp : 2 ^ (2 + L) ≤ A.card)
    (hm : ∀ x ∈ A, x < 3 ^ 11315 ∧ ¬ 3 ∣ x) :
    2 ^ L ≤ #{x ∈ A | Routed F q R C x} := by
  have hq' : q + R - 1 = 11314 := by omega
  rw [pow_add] at hp
  have hs : 4 * 2 ^ L ≤ A.card := hp
  have hv : ∀ x ∈ A, x < 3 ^ (q + R) ∧ ¬ 3 ∣ x := by rw [ht]; exact hm
  exact enough_survive hs (bad_bound h hq' he 1 (.inl rfl)) (bad_bound h hq' he 2 (.inr rfl))
    (discard_bound (F := F) (R := R) (C := C) hq hv)

end CollatzLocal.Narrow
end
