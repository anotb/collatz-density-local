module

public import Level.Count.Lift.Lift

/-!
# Passing between failure and success deficits

A single dyadic cut suffices at each conversion. The two powers are both
rounded outwards in the same direction. The conversion includes empty and
full sets, since no logarithm or division by a cardinality is involved.
-/

@[expose] public section
namespace CollatzLocal.Narrow

variable {G : Finset ℕ} {q R C x y : ℕ}

/-- A header reaching 1/182 of each digit suffices to start the short grid. -/
theorem deficit_start182 (h : ∀ i, (i = 1 ∨ i = 2) →
    182 * bad G q R C i ≤ 181 * 3 ^ (q + R - 1)) :
    Deficit G q R C 517 := by
  have hpow : 181 ^ 65536 * 2 ^ 517 ≤ 182 ^ 65536 := by decide +kernel
  intro i hi
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 182 ^ 65536)
  let a := bad G q R C i
  let b := 3 ^ (q + R - 1)
  calc
    _ = (182 * a) ^ 65536 * 2 ^ 517 := by rw [mul_pow, mul_assoc]
    _ ≤ (181 * b) ^ 65536 * 2 ^ 517 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h _ hi) _)
    _ = (181 ^ 65536 * 2 ^ 517) * b ^ 65536 := by rw [mul_pow, mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hpow

namespace LiftReplay

noncomputable def success (G : Finset ℕ) (q R C i : ℕ) : ℕ :=
  3 ^ (q + R - 1) - bad G q R C i

def Success (G : Finset ℕ) (q R C x : ℕ) : Prop :=
  ∀ i, (i = 1 ∨ i = 2) →
    (3 ^ (q + R - 1)) ^ 65536 ≤ (success G q R C i) ^ 65536 * 2 ^ x

def Above (D u x y : ℕ) : Prop :=
  u ≤ D ∧ D ^ 65536 ≤ u ^ 65536 * 2 ^ x ∧ D ^ 65536 ≤ (D - u) ^ 65536 * 2 ^ y

def Below (D u x y : ℕ) : Prop :=
  u ≤ D ∧ u ^ 65536 * 2 ^ x ≤ D ^ 65536 ∧ (D - u) ^ 65536 * 2 ^ y ≤ D ^ 65536

instance (D u x y : ℕ) : Decidable (Above D u x y) := by unfold Above; infer_instance
instance (D u x y : ℕ) : Decidable (Below D u x y) := by unfold Below; infer_instance

private theorem ratio {a b c d e m : ℕ} (hm : 0 < m) (h : a ^ m * e ≤ b ^ m)
    (h' : c ^ m ≤ d ^ m * e) : a * c ≤ b * d := by
  apply le_of_pow_le_pow_left₀ hm.ne' (Nat.zero_le _)
  rw [mul_pow, mul_pow]
  calc
    _ ≤ a ^ m * (d ^ m * e) := Nat.mul_le_mul_left _ h'
    _ = a ^ m * e * d ^ m := by rw [← mul_assoc, mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ h

private theorem rev_ratio {a b c d e m : ℕ} (hd : 0 < d) (h : a * d ≤ b * c)
    (h' : c ^ m * e ≤ d ^ m) : a ^ m * e ≤ b ^ m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m) hd)
  calc
    _ = (a * d) ^ m * e := by rw [mul_pow, mul_right_comm]
    _ ≤ (b * c) ^ m * e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = b ^ m * (c ^ m * e) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ h'

variable {D u : ℕ}

theorem Above.swap (h : Above D u x y) (hD : 0 < D) (h0 : Deficit G q R C x) :
    Success G q R C y := by
  intro i hi
  let n := 3 ^ (q + R - 1)
  let a := bad G q R C i
  have hu : a * D ≤ n * u := ratio (by decide : 0 < 65536) (h0 i hi) h.2.1
  have hn : n * (D - u) ≤ (n - a) * D := by
    rw [Nat.mul_sub, Nat.sub_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 65536) hD)
  calc
    _ ≤ n ^ 65536 * ((D-u) ^ 65536 * 2 ^ y) := Nat.mul_le_mul_left _ h.2.2
    _ = (n * (D-u)) ^ 65536 * 2 ^ y := by rw [mul_pow, mul_assoc]
    _ ≤ ((n-a) * D) ^ 65536 * 2 ^ y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ = _ := by rw [mul_pow, mul_right_comm]; rfl

theorem Below.swap (h : Below D u x y) (hD : 0 < D) (h0 : Success G q R C x) :
    Deficit G q R C y := by
  intro i hi
  let n := 3 ^ (q + R - 1)
  let a := bad G q R C i
  have hu : u * n ≤ D * (n - a) := ratio (by decide : 0 < 65536) h.2.1 (h0 i hi)
  have hn : a * D ≤ n * (D - u) := by
    rw [Nat.mul_sub, Nat.mul_comm a]
    rw [Nat.mul_sub, Nat.mul_comm u] at hu
    have he : D * a ≤ D * n := Nat.mul_le_mul_left _ (bad_le ..)
    rw [Nat.mul_comm D n] at hu he
    omega
  exact rev_ratio hD hn h.2.2

/-- Clearing the denominator of a gain on the success set. -/
def Boost (G : Finset ℕ) (q R C w K V : ℕ) : Prop :=
  ∀ i, (i = 1 ∨ i = 2) →
    ((3 ^ (q + R - 1)) ^ 65536) ^ w * 2 ^ K ≤
      ((success G q R C i) ^ 65536) ^ w * 2 ^ (V * w)

theorem Boost.apply {w K V : ℕ} (h : Boost G q R C w K V)
    (hw : 0 < w) (hx : V * w ≤ x * w + K) : Success G q R C x := by
  intro i hi
  apply le_of_pow_le_pow_left₀ hw.ne' (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ K)
  refine (h _ hi).trans ?_
  rw [mul_pow, ← pow_mul (2 : ℕ) x w, mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hx)

end LiftReplay
end CollatzLocal.Narrow
end
