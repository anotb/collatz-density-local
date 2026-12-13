module

public import Level.Family.Sprout

/-!
# Combining the two estimates

Their domains overlap. Take fourth powers to compare the integer
bounds exactly.
-/

@[expose] public section
namespace CollatzLocal.Gate

open Five

theorem fourth {N c A h : ℕ} (hp : N ≤ 2 ^ 16 * c ^ 4)
    (ha : N ≤ 2 ^ A) (hex : 3 * A + 16 ≤ 4 * h) :
    N ≤ 2 ^ h * c := by
  have hx : N ^ 4 ≤ (2 ^ h * c) ^ 4 := by
    calc
      N ^ 4 = N ^ 3 * N := pow_succ _ _
      _ ≤ (2 ^ A) ^ 3 * (2 ^ 16 * c ^ 4) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left ha 3) hp
      _ = 2 ^ (3 * A + 16) * c ^ 4 := by
        rw [← pow_mul, Nat.mul_comm A 3, ← Nat.mul_assoc, ← pow_add]
      _ ≤ 2 ^ (4 * h) * c ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hex)
      _ = (2 ^ h * c) ^ 4 := by rw [Nat.mul_comm 4 h, pow_mul, mul_pow]
  exact le_of_not_gt (fun h => hx.not_gt (Nat.pow_lt_pow_left h (by decide)))

theorem merge {N A h : ℕ} (hp : 2 ^ 9 ≤ N) (hex : 3 * A + 16 ≤ 4 * h)
    (late : 2 ^ A ≤ N → N ≤ 2 ^ h * (clockBand N).card) :
    N ≤ 2 ^ h * (clockBand N).card := by
  rcases le_total (2 ^ A) N with ha | ha
  · exact late ha
  · exact fourth (Sprout.power_low N hp) ha hex

theorem floor_general {N h : ℕ} (hh : 9 ≤ h)
    (hl : 2 ^ 9 ≤ N → N ≤ 2 ^ h * (clockBand N).card) :
    ⌊(1 / 2 ^ h : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply clock_floor_of_large
  intro hN
  have hN' : 2 ^ h ≤ N := by exact_mod_cast hN
  have hc := hl ((Nat.pow_le_pow_right (by decide) hh).trans hN')
  apply Nat.floor_le_of_le
  rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ h)]
  exact_mod_cast hc

theorem count_scale {m N B t c : ℕ} (ht : 0 < t) (h : t ≤ 2 ^ m * B)
    (hcard : (N : ℝ) / (2 ^ 14 * t) ≤ c) :
    (N : ℝ) ≤ 2 ^ (m + 14) * B * (c : ℝ) := by
  have hden : 0 < (2 : ℝ) ^ 14 * t := by positivity
  have h' := (div_le_iff₀ hden).mp hcard
  have hreal : (t : ℝ) ≤ 2 ^ m * B := by exact_mod_cast h
  calc
    _ ≤ c * ((2 : ℝ)^14 * t) := h'
    _ ≤ c * ((2 : ℝ)^14 * (2 ^ m * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreal (by positivity))
        (Nat.cast_nonneg c)
    _ = _ := by rw [pow_add]; ring

end CollatzLocal.Gate
end
