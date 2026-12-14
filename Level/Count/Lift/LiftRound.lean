module

public import Level.Count.Lift.LiftPad

/-!
# Converting the counting inequality into a fixed-point deficit

The certificate uses a dyadic rational `u / 2^51` above the old bad
fraction. Two comparisons of 256th powers suffice for a bound with
denominator 65536. The large population powers only occur symbolically.
-/

@[expose] public section
namespace CollatzLocal.Narrow

variable {G F : Finset ℕ} {q R C s d x y z u v : ℕ}

def LiftCheck (d x y z u v : ℕ) : Prop :=
  256 * z ≤ x ∧ y ≤ 256 * v ∧
    (2 ^ 51) ^ 256 ≤ u ^ 256 * 2 ^ z ∧
    ((d - 1) * u + 2 ^ 51) ^ 256 * 2 ^ v ≤ (2 ^ 51 * d) ^ 256

private theorem scaled_upper {a b A u m x : ℕ} (hm : m ≠ 0)
    (h : a ^ m * 2 ^ x ≤ b ^ m) (hu : A ^ m ≤ u ^ m * 2 ^ x) :
    a * A ≤ b * u := by
  apply le_of_pow_le_pow_left₀ hm (Nat.zero_le _)
  rw [mul_pow, mul_pow]
  calc
    _ ≤ a ^ m * (u ^ m * 2 ^ x) := Nat.mul_le_mul_left _ hu
    _ = a ^ m * 2 ^ x * u ^ m := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h

private theorem scaled_lower {a b A u m x : ℕ} (hA : 0 < A)
    (h : a * A ≤ b * u) (hv : u ^ m * 2 ^ x ≤ A ^ m) :
    a ^ m * 2 ^ x ≤ b ^ m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m) hA)
  calc
    _ = (a * A) ^ m * 2 ^ x := by rw [mul_pow, mul_right_comm]
    _ ≤ (b * u) ^ m * 2 ^ x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = b ^ m * (u ^ m * 2 ^ x) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hv

private theorem pass_fraction {a b f n A u d : ℕ}
    (h : a * A ≤ b * u) (hf : d * f ≤ ((d - 1) * a + b) * n) :
    f * (A * d) ≤ b * n * ((d - 1) * u + A) := by
  calc
    _ = d * f * A := by ac_rfl
    _ ≤ ((d - 1) * a + b) * n * A := Nat.mul_le_mul_right _ hf
    _ = ((d - 1) * (a * A) + b * A) * n := by ring
    _ ≤ ((d - 1) * (b * u) + b * A) * n :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
    _ = _ := by ring

private theorem raise256 {a k : ℕ} :
    (a ^ 256 * 2 ^ k) ^ 256 = a ^ 65536 * 2 ^ (256 * k) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k]

private theorem pass_deficit {a b f n A : ℕ} (hA : 0 < A) (hd : 0 < d)
    (ha : a ^ 65536 * 2 ^ (256 * z) ≤ b ^ 65536)
    (hf : d * f ≤ ((d - 1) * a + b) * n)
    (hu : A ^ 256 ≤ u ^ 256 * 2 ^ z)
    (hv : ((d - 1) * u + A) ^ 256 * 2 ^ v ≤ (A * d) ^ 256) :
    f ^ 65536 * 2 ^ (256 * v) ≤ (b * n) ^ 65536 := by
  have hu' := Nat.pow_le_pow_left hu 256
  have hv' := Nat.pow_le_pow_left hv 256
  rw [raise256, ← pow_mul] at hu' hv'
  have h := scaled_upper (by decide : 65536 ≠ 0) ha hu'
  exact scaled_lower (Nat.mul_pos hA hd) (pass_fraction h hf) hv'

theorem Deficit.lift (h : Deficit G q R C x) (hq : 0 < q) (hd : 0 < d)
    (loss : LiftLoss G F q s d) (check : LiftCheck d x y z u v) :
    Deficit F (q + s) R C y := by
  obtain ⟨hx, hy, hu, hv⟩ := check
  refine Deficit.weaken (x := 256 * v) ?_ hy
  intro i hi
  have e : 3 ^ (q + s + R - 1) = 3 ^ (q + R - 1) * 3 ^ s := by
    rw [show q + s + R - 1 = q + R - 1 + s by omega, pow_add]
  rw [e]
  exact pass_deficit (by positivity : 0 < 2 ^ 51) hd
    (h.weaken hx i hi) (bad_lift hq hd loss R C i) hu hv

end CollatzLocal.Narrow
end
