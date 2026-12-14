module

public import Level.Count.Delay.DelayedModeProduct
public import Level.Count.Delay.DelayedWindow
public import Level.Count.Delay.DelayedShortDefs
public import Level.Count.Arc.ArcMovement
import Mathlib.Algebra.Polynomial.Coeff

/-!
# A simultaneous bound on eighty signed count coefficients

An input row occupies positions off through off+63. Convolution with
the signed count polynomial adds sixteen positions. Each real and
imaginary coordinate is rounded down after the product. Two extra
units in the rounded norm cover the discarded remainders.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Finset Column Diagonal
open Five.Baby (coord)

variable {p : ℕ → Column.Pair ℤ} {i j : ℕ}

namespace Mode

def pair (p : ℕ → Column.Pair ℤ) (i j : ℕ) : Column.Pair ℤ :=
  ⟨rounded (fun k => (p k).x) i j, rounded (fun k => (p k).y) i j⟩

def field (p : ℕ → Column.Pair ℤ) (i j : ℕ) : ℕ :=
  2 ^ 16 * (Column.length (pair p i j) + 2)

theorem pair_box (hp : ∀ j < 64, Box (2 ^ 51) (p j)) (hi : i < 16) (j : ℕ) :
    Box (2 ^ 51) (pair p i j) :=
  ⟨rounded_le (f := fun k => (p k).x) (fun k hk => (hp k hk).1) hi j,
    rounded_le (f := fun k => (p k).y) (fun k hk => (hp k hk).2) hi j⟩

theorem field_lt (hp : ∀ j < 64, Box (2 ^ 51) (p j)) (hi : i < 16) (j : ℕ) :
    field p i j < 2 ^ 126 := by
  have h := Trace.length_le (pair_box hp hi j)
  unfold field
  omega

theorem fields_fit (hp : ∀ j < 64, Box (2 ^ 51) (p j)) (hi : i < 16) :
    Radix B 80 (field p i) :=
  fun j _ => (field_lt hp hi j).trans (by decide +kernel)

theorem packed_eq (hp : ∀ j < 64, Box (2 ^ 51) (p j)) (hi : i < 16) :
    mode (packed 128 64 (2 ^ 51) p) i = vec B 80 (field p i) := by
  have hx := component_eq (f := fun k => (p k).x) (fun k hk => (hp k hk).1) hi
  have hy := component_eq (f := fun k => (p k).y) (fun k hk => (hp k hk).2) hi
  have h : mode (packed 128 64 (2 ^ 51) p) i =
      (magnitude 80 (packed 128 80 (2 ^ 51) (pair p i)) + 2 * copies B 80) <<< 16 := by
    simp only [mode, packed, pair, hx, hy]
  rw [h, magnitude_eq (P := pair p i) (fun j _ => pair_box hp hi j),
    copies_eq (by decide +kernel : 1 < B), add_vec, Nat.shiftLeft_eq,
    mul_comm _ (2 ^ 16), Diagonal.scale]
  rfl

theorem digit_eq (hp : ∀ j < 64, Box (2 ^ 51) (p j)) (hi : i < 16) (hj : j < 80) :
    digit (mode (packed 128 64 (2 ^ 51) p) i) j = field p i j := by
  rw [digit, Nat.shiftRight_eq_div_pow, pow_mul, packed_eq hp hi]
  exact (fields_fit hp hi).get hj

theorem digit_shift (x off j : ℕ) : digit (x <<< (128 * off)) (off + j) = digit x j := by
  rw [digit, digit, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mul_add, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]

private theorem kernel_eq (hi : i < 16) {l : ℕ} (hl : l < 17) :
    kernel 16 i l = (coeff i l : ℝ) / 2 ^ 16 := by
  have h := Orbit.signed_eq (M := 16) (i := i + 1) (l := l) (by omega) (by omega)
  rw [Five.Kraw.K, Five.Kraw.row] at h
  rw [kernel, Five.Tilt.D, mul_comm ((1 - Polynomial.X : Polynomial ℝ) ^ (i + 1)), ← h, coeff]
  ring

def raw (p : ℕ → Column.Pair ℤ) (i j : ℕ) : Column.Pair ℤ :=
  ⟨convolution (fun k => (p k).x) i j, convolution (fun k => (p k).y) i j⟩

private theorem mixed_eq (p : ℕ → Column.Pair ℤ) (hi : i < 16) (off j : ℕ) :
    mixed (fun a => if off ≤ a ∧ a < off + 64 then Short.val (p (a - off)) else 0)
      16 i (off + j) =
    coord (raw p i j).x (raw p i j).y / 2 ^ 64 := by
  simp only [mixed, raw, convolution, coord, Int.cast_sum, sum_mul, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun l hl => ?_
  rw [kernel_eq hi (mem_range.mp hl)]
  by_cases h : l ≤ j ∧ j < l + 64
  · have h' : off ≤ off + j - l ∧ off + j - l < off + 64 := by omega
    simp only [ite_eq_left (by omega : l ≤ off + j), ite_eq_left h', sample, ite_eq_left h,
      show off + j - l - off = j - l by omega, Short.val, ArcInteger.value, Short.D,
      ArcInteger.R48, asPoint, coord]
    push_cast
    ring
  by_cases hl' : l ≤ off + j
  · have h' : ¬(off ≤ off + j - l ∧ off + j - l < off + 64) := by omega
    simp [sample, h, hl', h']
  simp [sample, h, hl']

private theorem rounding (x y : ℤ) :
    ‖coord x y‖ ≤
      ((2 ^ 16 * (Column.length ⟨x / 2 ^ 16, y / 2 ^ 16⟩ + 2) : ℕ) : ℝ) := by
  let q : Column.Pair ℤ := ⟨x / 2 ^ 16, y / 2 ^ 16⟩
  have hq : ‖coord q.x q.y‖ ≤ (Column.length q : ℝ) :=
    Five.Baby.Inside.norm (Column.length_valid q)
  have hr : ‖coord (x % 2 ^ 16) (y % 2 ^ 16)‖ ≤ ((2 ^ 17 : ℕ) : ℝ) := by
    apply Five.Baby.Inside.norm
    rw [Five.Baby.Inside]
    have h (z : ℤ) : z % 2 ^ 16 * (z % 2 ^ 16) ≤ 2 ^ 16 * 2 ^ 16 :=
      mul_self_le_mul_self (by omega) (by omega)
    exact (add_le_add (h x) (h y)).trans (by norm_num)
  have he (z : ℤ) : (z : ℂ) =
      2 ^ 16 * ((z / 2 ^ 16 : ℤ) : ℂ) + ((z % 2 ^ 16 : ℤ) : ℂ) := by
    exact_mod_cast (show z = 2 ^ 16 * (z / 2 ^ 16) + z % 2 ^ 16 by omega)
  have hxy : coord x y = 2 ^ 16 * coord q.x q.y + coord (x % 2 ^ 16) (y % 2 ^ 16) := by
    simp only [coord, q]
    linear_combination he x + Complex.I * he y
  rw [hxy]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_ofNat]
  refine (add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2 ^ 16))
    hr).trans_eq ?_
  change 2 ^ 16 * (Column.length q : ℝ) + ((2 ^ 17 : ℕ) : ℝ) =
    ((2 ^ 16 * (Column.length q + 2) : ℕ) : ℝ)
  push_cast
  ring

theorem scaled (p : ℕ → Column.Pair ℤ) (hi : i < 16) (off j : ℕ) :
    ‖mixed (fun a => if off ≤ a ∧ a < off + 64 then Short.val (p (a - off)) else 0)
      16 i (off + j)‖ ≤ (field p i j : ℝ) / 2 ^ 64 := by
  rw [mixed_eq p hi, norm_div, norm_pow, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (rounding (raw p i j).x (raw p i j).y) (by positivity)

end Mode

theorem mode_lt (hp : ∀ j < 64, Box (2 ^ 51) (p j)) (hi : i < 16) :
    mode (packed 128 64 (2 ^ 51) p) i < 2 ^ (128 * 80) := by
  rw [Mode.packed_eq hp hi, pow_mul]
  exact (Mode.fields_fit hp hi).lt

theorem mode_digit_lt (hp : ∀ j < 64, Box (2 ^ 51) (p j)) (hi : i < 16) (j : ℕ) :
    digit (mode (packed 128 64 (2 ^ 51) p) i) j < 2 ^ 126 := by
  rcases lt_or_ge j 80 with h | h
  · rw [Mode.digit_eq hp hi h]
    exact Mode.field_lt hp hi j
  have ht := (Mode.fields_fit hp hi).lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < B) h)
  rw [Mode.packed_eq hp hi, digit, Nat.shiftRight_eq_div_pow, pow_mul,
    Nat.div_eq_of_lt ht, Nat.zero_mod]
  positivity

theorem mode_bound (hp : ∀ j < 64, Box (2 ^ 51) (p j)) (hi : i < 16) (off j : ℕ) :
    ‖mixed (fun a => if off ≤ a ∧ a < off + 64 then Short.val (p (a - off)) else 0) 16 i j‖ ≤
      scaleAt (mode (packed 128 64 (2 ^ 51) p) i <<< (128 * off)) j := by
  by_cases h : off ≤ j ∧ j < off + 80
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
    rw [scaleAt, Mode.digit_shift, Mode.digit_eq hp hi (by omega : k < 80)]
    exact Mode.scaled p hi off k
  rw [mixed, sum_eq_zero, norm_zero, scaleAt]
  · positivity
  intro l hl
  rw [mem_range] at hl
  split
  · rw [ite_eq_right (by omega : ¬(off ≤ j - l ∧ j - l < off + 64)), zero_mul]
  · rfl

end CollatzLocal.Narrow.Delayed.Window
end
