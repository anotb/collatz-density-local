module

public import Level.Family.All
public import Level.Short.SproutSquare

/-!
# Interpolating the square and density bounds

The finite range uses the square bound alone. No lower bound on the
number of visits at a fixed large ternary precision enters this step.
-/

@[expose] public section
namespace CollatzLocal.Gate

open Five

variable {N M c h : ℕ}

theorem interpolate (hs : N ≤ 2 ^ 20 * c ^ 2)
    (hN : N ≤ 2 ^ M) (hex : M + 20 ≤ 2 * h) : N ≤ 2 ^ h * c := by
  have hu : N ^ 2 ≤ (2 ^ h * c) ^ 2 := by
    calc
      N ^ 2 = N * N := sq _
      _ ≤ 2 ^ M * (2 ^ 20 * c ^ 2) := Nat.mul_le_mul hN hs
      _ = 2 ^ (M + 20) * c ^ 2 := by rw [pow_add, Nat.mul_assoc]
      _ ≤ 2 ^ (2 * h) * c ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hex)
      _ = (2 ^ h * c) ^ 2 := by rw [Nat.mul_comm 2 h, pow_mul, mul_pow]
  exact le_of_not_gt (fun h => hu.not_gt (Nat.pow_lt_pow_left h (by decide)))

end CollatzLocal.Gate
end
