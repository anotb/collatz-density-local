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

open Classical in
theorem discard_bound (hq : 0 < q)
    (hm : ∀ x ∈ A, x < 3 ^ (q + R) ∧ ¬ 3 ∣ x) :
    A.card ≤ #{x ∈ A | Routed F q R C x} + bad F q R C 1 + bad F q R C 2 := by
  let D (i : ℕ) := {u ∈ range (3 ^ (q + R - 1)) | ¬ Routed F q R C (i + 3 * u)}
  let B (i : ℕ) := (D i).image (fun u => i + 3 * u)
  have count (i : ℕ) : (B i).card ≤ bad F q R C i := card_image_le
  let G := {x ∈ A | Routed F q R C x}
  have hsub : A ⊆ G ∪ B 1 ∪ B 2 := by
    intro x hx
    by_cases hr : Routed F q R C x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hr⟩))
    obtain ⟨hb,hu⟩ := hm x hx
    have hp : 3 ^ (q + R) = 3 * 3 ^ (q + R - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q + R), pow_succ']
    rw [hp] at hb
    have hit (i : ℕ) (he : x = i + 3 * (x / 3)) : x ∈ B i := by
      refine mem_image.mpr ⟨x / 3, mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,he.symm⟩
      rw [← he]
      exact hr
    rw [Nat.dvd_iff_mod_eq_zero] at hu
    rcases (by omega : x = 1 + 3 * (x / 3) ∨ x = 2 + 3 * (x / 3)) with h | h
    · exact mem_union_left _ (mem_union_right _ (hit 1 h))
    · exact mem_union_right _ (hit 2 h)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left (count 1) _)) (count 2)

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
