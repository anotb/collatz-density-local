module

public import RenewGrowth
public import RenewSeal

/-!
# Two-clock growth at exponent 37/43

The weight multipliers and all their lifted comparisons are checked
by the kernel. Multiplying by N^6 gives the finite fraction estimates
on exactly the original open band, with both deadlines unchanged.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Five

set_option exponentiation.threshold 1000

theorem power (N : ℕ) (h : 2^18 ≤ N) :
    N^37 ≤ 2^829 * (clockBand N).card^43 :=
  power_of_certificate verified N h

theorem count {h k : ℕ} (hl : 18 ≤ h) (hk : 829 + 43*k ≤ 37*h) :
    2^k ≤ (clockBand (2^h)).card := by
  apply (Nat.pow_le_pow_iff_left (by decide : (43:ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 829)
  refine le_trans ?_ (power (2^h) (Nat.pow_le_pow_right (by decide) hl))
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem floor_of_count {N P : ℕ} (hp : 18 ≤ P)
    (hc : 2^18 ≤ N → N ≤ 2^P * (clockBand N).card) :
    ⌊(1 / 2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply clock_floor_of_large
  intro hN
  have hN' : 2^P ≤ N := by exact_mod_cast hN
  have hg := hc ((Nat.pow_le_pow_right (by decide) hp).trans hN')
  apply Nat.floor_le_of_le
  rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℚ) < 2^P)]
  exact_mod_cast hg

theorem finite_bound {N B P : ℕ} (hn : N ≤ 2^B)
    (hb : 6*B + 829 ≤ 43*P) : ⌊(1 / 2^P : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  floor_of_count (by omega) fun h =>
    interpolate (k:=6) (by decide) (power N h) hn (by omega)

/-- Larger cutoffs can be treated by a separate lower bound. -/
theorem merge {N B P : ℕ} (hb : 6*B + 829 ≤ 43*P)
    (late : 2^B ≤ N → N ≤ 2^P * (clockBand N).card) :
    ⌊(1 / 2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  rcases le_total N (2^B) with h | h
  · exact finite_bound h hb
  exact floor_of_count (by omega) fun _ => late h

theorem finite_k4 (N : ℕ) (h : N ≤ 2^469536) :
    ⌊(1 / 2^(65536 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  finite_bound h (by decide)

theorem finite_k3 (N : ℕ) (h : N ≤ 2^1696) :
    ⌊(1 / 2^(256 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  finite_bound h (by decide)

theorem k4_of_large (late : ∀ N, 2^469536 ≤ N → N ≤ 2^65536 * (clockBand N).card)
    (N : ℕ) : ⌊(1 / 2^(65536 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  merge (by decide : 6*469536 + 829 ≤ 43*65536) (late N)

#print axioms power
#print axioms count
#print axioms finite_bound
#print axioms merge
#print axioms finite_k4
#print axioms finite_k3
#print axioms k4_of_large

end CollatzLocal.Narrow.Renew
end
