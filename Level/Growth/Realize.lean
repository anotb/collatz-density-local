module

public import Level.Growth.Combined
public import Level.Header.Carry

/-!
# From authorized binary changes to actual translations

The correction costs twenty rows and is independent of the initial
point, the marked positions and their total price.
-/

@[expose] public section
namespace FourRoute.Wide

open Finset
open scoped Pointwise
open Route (P)

def Hit (R : ℕ → ℤ → Prop) (m r x y : ℕ) : Prop :=
  ∃ j ≤ r, ∃ w : ℤ, R j w ∧ w ≡ -Q * ((y : ℤ) - x) [ZMOD (2 : ℤ) ^ m]

def pay (r : ℕ) := rows r + 20

def Realizes (n m : ℕ) (T : Finset (ZMod (P n))) : Prop :=
  T.Nonempty ∧ ∃ R : ℕ → ℤ → Prop, Choices m (m + 1260) (m + 10080) R ∧
    ∀ r ≤ m + 1260, ∃ b : ZMod (P n), ∀ x y : ℕ,
      x < 2 ^ m → y < 2 ^ m → Hit R m r x y →
      (y : ZMod (P n)) - x + b ∈ pay r • T

private theorem carry_dvd {m : ℕ} {a d : ℤ}
    (h : -Q * a ≡ -Q * d [ZMOD (2 : ℤ) ^ m]) :
    (2 : ℤ) ^ m ∣ d - a := by
  have hd := h.dvd
  rw [← mul_sub] at hd
  have hcop : IsCoprime ((2 : ℤ) ^ m) (-Q) := by
    apply IsCoprime.pow_left
    exact ⟨88574, 1, by norm_num [Q]⟩
  exact hcop.dvd_of_dvd_mul_left hd

private theorem carry_bound {m L B x y : ℕ} {a c : ℤ} (hL : L + 1 < 2 ^ B)
    (hx : x < 2 ^ m) (hy : y < 2 ^ m) (ha : |a| ≤ (L : ℤ) * 2 ^ (m + 33))
    (hc : (y : ℤ) - x - a = 2 ^ m * c) :
    |c| < (2 : ℤ) ^ (B + 33) := by
  have hx' : (x : ℤ) < 2 ^ m := by exact_mod_cast hx
  have hy' : (y : ℤ) < 2 ^ m := by exact_mod_cast hy
  have hscale : (2 : ℤ) ^ m ≤ 2 ^ (m + 33) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hsize : (L : ℤ) + 1 < 2 ^ B := by exact_mod_cast hL
  have h : |(y : ℤ) - x - a| ≤ ((L : ℤ) + 1) * 2 ^ (m + 33) := by
    rw [abs_le] at ha
    rw [abs_le, add_mul, one_mul]
    omega
  rw [hc, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ m)] at h
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℤ) ≤ 2 ^ m)
  refine lt_of_le_of_lt h ((mul_lt_mul_of_pos_right hsize (by positivity :
    (0 : ℤ) < 2 ^ (m + 33))).trans_eq ?_)
  rw [← pow_add, ← pow_add, show B + (m + 33) = m + (B + 33) by omega]

private theorem lift {m D n j x v : ℕ} {z y b a : ℤ}
    (hb : Small m D z y b) (ha : Move m D z y b (rows j) a)
    {d c : ℤ} {r : ℕ} (hj : j ≤ r)
    (hd : SumShift 20 D z y (d + 2 ^ m * c))
    (he : (v : ℤ) - x - a = 2 ^ m * c) :
    (v : ZMod (P n)) - x + (((rows r : ℤ) * b + d : ℤ) : ZMod (P n)) ∈
      pay r • shifts n D z y := by
  have hp := ha.sum.pad hb.1 (by unfold rows; omega : rows j ≤ rows r)
  have h := (hp.add hd).mem n
  rw [show a + (rows r : ℤ) * b + (d + 2 ^ m * c) =
    (v : ℤ) - x + ((rows r : ℤ) * b + d) by rw [← he]; ring] at h
  rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  exact h

theorem realizes {m D n : ℕ} (H : Book) (hm : 210 ≤ m) (hu : m < 260000)
    (hD : m + 92 ≤ D) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) :
    Realizes n m (shifts n D z y) := by
  obtain ⟨b, hb, hc⟩ := combined H (by omega : m + 40 ≤ D) hm hz y
  obtain ⟨d, hd⟩ := repairs H hz y hD
  refine ⟨⟨_, hb.1.mem n⟩, _, hc, ?_⟩
  intro r hr
  refine ⟨(((rows r : ℤ) * b + d : ℤ) : ZMod (P n)), ?_⟩
  intro x v hx hv h
  obtain ⟨j, hj, w, ⟨a, ha, rfl⟩, hw⟩ := h
  obtain ⟨c, he⟩ := carry_dvd hw
  have hl : rows j + 1 < 2 ^ 16 := by unfold rows; omega
  have hsmall := carry_bound hl hx hv ha.bound he
  exact lift hb ha hj (hd c hsmall) he

end FourRoute.Wide
end
