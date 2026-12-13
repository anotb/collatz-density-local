module

public import Level.Short.SproutSquare
public import Level.Family.All

/-!
# Matching the square-root estimate to the linear estimate
-/

@[expose] public section
namespace CollatzLocal.Gate.Fine

open CollatzLocal.Five

theorem square_bound {N c A h : ℕ} (hp : N ≤ 2 ^ 20 * c ^ 2)
    (ha : N ≤ 2 ^ A) (hex : A + 20 ≤ 2 * h) :
    N ≤ 2 ^ h * c := by
  have hx : N ^ 2 ≤ (2 ^ h * c) ^ 2 := by
    calc
      N ^ 2 = N * N := sq _
      _ ≤ 2 ^ A * (2 ^ 20 * c ^ 2) := Nat.mul_le_mul ha hp
      _ = 2 ^ (A + 20) * c ^ 2 := by rw [← Nat.mul_assoc, ← pow_add]
      _ ≤ 2 ^ (2 * h) * c ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hex)
      _ = (2 ^ h * c) ^ 2 := by rw [Nat.mul_comm 2 h, pow_mul, mul_pow]
  exact le_of_not_gt (fun h => hx.not_gt (Nat.pow_lt_pow_left h (by decide)))

theorem merge {N A h : ℕ} (hp : 2 ^ 9 ≤ N) (hex : A + 20 ≤ 2 * h)
    (late : 2 ^ A ≤ N → N ≤ 2 ^ h * (clockBand N).card) :
    N ≤ 2 ^ h * (clockBand N).card := by
  rcases le_total (2 ^ A) N with ha | ha
  · exact late ha
  · exact square_bound (Sprout.square N hp) ha hex

end CollatzLocal.Gate.Fine
end
