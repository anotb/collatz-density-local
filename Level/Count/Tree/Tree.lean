module

public import Level.Count.Main.Interpolate

/-!
# The finite range for the two-clock estimate

The square estimate already covers all cutoffs up to 2^831620.
The receiver argument only needs the part through 2^435861.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Five

theorem finite_nat {N : ℕ} (hlo : 2 ^ 9 ≤ N) (hhi : N ≤ 2 ^ 831620) :
    N ≤ 2 ^ 415820 * (clockBand N).card :=
  Gate.interpolate (Sprout.square N hlo) hhi (by decide)

theorem small_nat {N : ℕ} (hlo : 2 ^ 415820 ≤ N) (hhi : N ≤ 2 ^ 435861) :
    N ≤ 2 ^ 415820 * (clockBand N).card :=
  finite_nat ((Nat.pow_le_pow_right (by decide) (by decide : 9 ≤ 415820)).trans hlo)
    (hhi.trans (Nat.pow_le_pow_right (by decide) (by decide : 435861 ≤ 831620)))

theorem finite_floor {N : ℕ} (hhi : N ≤ 2 ^ 831620) :
    ⌊(1 / 2 ^ (415820 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  Gate.floor_general (by decide) fun h => finite_nat h hhi

theorem merge (N : ℕ)
    (late : 2 ^ 435861 ≤ N → N ≤ 2 ^ 415820 * (clockBand N).card) :
    ⌊(1 / 2 ^ (415820 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply Gate.floor_general (by decide)
  intro hlo
  rcases le_total (2 ^ 435861) N with h | h
  · exact late h
  exact finite_nat hlo (h.trans (Nat.pow_le_pow_right (by decide) (by decide : 435861 ≤ 831620)))

end CollatzLocal.Narrow
end
