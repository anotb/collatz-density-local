module

public import Level.Five.BlockTrace

/-!
# Positions of the inverse odd steps

The initial power and all trailing doublings are part of the duration.
Placing two lists of positions in adjacent intervals concatenates their paths.
-/

@[expose] public section
namespace FourRoute.Wide

/-- A choice of r strictly decreasing positions below D, with numerator x. -/
inductive Row : ℕ → ℕ → ℤ → Prop
  | nil (D : ℕ) : Row 0 D 0
  | cons {r D i : ℕ} {x : ℤ} (hi : i < D) (h : Row r i x) :
      Row (r + 1) D (2 ^ i + 3 * x)

namespace Row

variable {r s A B D i : ℕ} {x y : ℤ}

theorem raise (h : Row r A x) (he : A ≤ B) : Row r B x := by
  cases h with
  | nil => exact nil _
  | cons hi hh => exact cons (hi.trans_le he) hh

theorem join (hu : Row r A x) (hv : Row s B y) :
    Row (r + s) (A + B) (x * 2 ^ B + 3 ^ r * y) := by
  induction hu with
  | nil =>
    rw [Nat.zero_add, zero_mul, zero_add, pow_zero, one_mul]
    exact hv.raise (Nat.le_add_left _ _)
  | @cons r D i x hi hu ih =>
    rw [Nat.succ_add, add_mul, ← pow_add, pow_succ' (3 : ℤ),
      mul_assoc (3 : ℤ) x, mul_assoc (3 : ℤ) (3 ^ r), add_assoc, ← mul_add]
    exact cons (Nat.add_lt_add_right hi B) ih

theorem shift (hu : Row r A x) (i : ℕ) : Row r (A + i) (x * 2 ^ i) := by
  simpa only [Nat.add_zero, mul_zero, add_zero] using hu.join (nil i)

theorem bounds (h : Row r D x) : 0 ≤ x ∧ x ≤ 3 ^ r * 2 ^ D := by
  induction h with
  | nil => exact ⟨le_rfl, by positivity⟩
  | @cons r D i x hi _ ih =>
    have hl : (2 : ℤ) ^ (i + 1) ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hi
    have hp : 1 ≤ (3 : ℤ) ^ r := one_le_pow₀ (by norm_num)
    have he := mul_le_mul_of_nonneg_left hl (show (0 : ℤ) ≤ 3 ^ (r+1) by positivity)
    rw [pow_succ, pow_succ] at he
    constructor
    · linarith only [ih.1, (by positivity : (0 : ℤ) ≤ 2 ^ i)]
    rw [pow_succ]
    linarith only [ih.2, he, mul_le_mul_of_nonneg_right hp
      (by positivity : (0 : ℤ) ≤ 2 ^ i), (by positivity : (0 : ℤ) ≤ 2 ^ i)]

/-- Integrality of the endpoint forces the divisibility at every earlier step. -/
theorem trace (h : Row r D x) {a : ℕ} {v : ℤ} (ha : 0 < a)
    (he : (2 : ℤ) ^ D * a - x = 3 ^ r * v) :
    ∃ t : ℕ, (t : ℤ) = v ∧ Trace a t r D := by
  induction h generalizing a with
  | nil D =>
    refine ⟨2 ^ D * a, ?_, ?_⟩
    · simpa using he
    · simpa only [zero_add] using (Trace.refl ha).doubles D
  | @cons r D i x hi _ ih =>
    let d := D - i
    have hd : 1 ≤ d := Nat.sub_pos_of_lt hi
    have hsum : i + d = D := Nat.add_sub_cancel' hi.le
    have hf : (2 : ℤ) ^ i * (2 ^ d * a - 1) = 3 * (3 ^ r * v + x) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_add, hsum]
      rw [pow_succ' (3 : ℤ) r] at he
      linear_combination he
    have h3 : (3 : ℤ) ∣ 2 ^ d * a - 1 := by
      have hc : (3 : ℤ) ∣ 2 ^ i * (2 ^ d * a - 1) := ⟨_, hf⟩
      exact (Int.prime_three.dvd_or_dvd hc).resolve_left
        (CollatzPosDens.Level.DesignP.three_not_dvd_two_pow _)
    obtain ⟨u, hu, hu'⟩ := pred_of_dvd ha hd h3
    have hu3 : (2 : ℤ) ^ d * a - 1 = 3 * u := by
      have h' := congrArg (Nat.cast : ℕ → ℤ) hu
      push_cast at h'
      linarith only [h']
    rw [hu3, mul_left_comm] at hf
    have hx : (2 : ℤ) ^ i * u - x = 3 ^ r * v :=
      sub_eq_of_eq_add (mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hf)
    obtain ⟨t, ht, hp⟩ := ih hu'.pos hx
    have h1 : Trace a u 1 d := by
      simpa only [zero_add] using (Trace.refl ha).letter hd hu' hu
    have hn := h1.trans hp
    rw [Nat.add_comm 1, Nat.add_comm d, hsum] at hn
    exact ⟨t, ht, hn⟩

end Row

end FourRoute.Wide
end
