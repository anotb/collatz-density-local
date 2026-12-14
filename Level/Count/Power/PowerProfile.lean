module

public import Level.Five.PrefixMarkDefs
public import Mathlib.Analysis.Real.Sqrt

/-!
# The pointwise unmarked scale

Up to depth 435 the weights are rational. Thereafter the square is
rational. Keeping natural numerators and denominators makes comparison
with integer tables independent of any rounding convention.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open CollatzPosDens

def unmarkedNum (s : ℕ) : ℕ :=
  17150 ^ min s 1 * 12460 ^ min (s - 1) 14 *
    10695 ^ min (s - 15) 70 * 10185 ^ min (s - 85) 350

def unmarkedDen (s : ℕ) : ℕ := 10000 ^ min s 435

noncomputable def unmarkedWeight (s : ℕ) : ℝ :=
  (unmarkedNum s : ℝ) / unmarkedDen s * √(((max s 435 : ℕ) : ℝ) ^ 5 / 435 ^ 5)

def PrimitiveProfile : Prop :=
  ∀ s : ℕ, ∀ x : ResidueGroup s, IsUnit x → ‖refLawDft s x‖ ≤ 1 / unmarkedWeight s

theorem unmarkedNum_pos (s : ℕ) : 0 < unmarkedNum s := by
  unfold unmarkedNum
  positivity

theorem unmarkedDen_pos (s : ℕ) : 0 < unmarkedDen s := by
  unfold unmarkedDen
  positivity

theorem unmarkedWeight_pos (s : ℕ) : 0 < unmarkedWeight s := by
  have hn := unmarkedNum_pos s
  have hd := unmarkedDen_pos s
  have hm : 0 < max s 435 := by omega
  unfold unmarkedWeight
  positivity

theorem unmarkedWeight_sq (s : ℕ) :
    unmarkedWeight s ^ 2 =
      ((unmarkedNum s ^ 2 * max s 435 ^ 5 : ℕ) : ℝ) /
        ((unmarkedDen s ^ 2 * 435 ^ 5 : ℕ) : ℝ) := by
  rw [unmarkedWeight, mul_pow, Real.sq_sqrt (by positivity), div_pow, div_mul_div_comm]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem unmarkedWeight_early {s : ℕ} (hs : s ≤ 435) :
    unmarkedWeight s = (unmarkedNum s : ℝ) / unmarkedDen s := by
  rw [unmarkedWeight, max_eq_right hs, Nat.cast_ofNat,
    div_self (by positivity : (435 : ℝ) ^ 5 ≠ 0), Real.sqrt_one, mul_one]

theorem unmarkedWeight_late {s : ℕ} (hs : 435 ≤ s) :
    unmarkedWeight s ^ 2 = unmarkedWeight 435 ^ 2 * ((s : ℝ) ^ 5 / 435 ^ 5) := by
  have hn : unmarkedNum s = unmarkedNum 435 := by
    unfold unmarkedNum
    rw [min_eq_right (by omega : 1 ≤ s), min_eq_right (by omega : 14 ≤ s - 1),
      min_eq_right (by omega : 70 ≤ s - 15), min_eq_right (by omega : 350 ≤ s - 85)]
    rfl
  have hd : unmarkedDen s = unmarkedDen 435 := by
    rw [unmarkedDen, min_eq_right hs]
    rfl
  rw [unmarkedWeight_early (le_refl 435), unmarkedWeight, hn, hd, max_eq_left hs,
    mul_pow, Real.sq_sqrt (by positivity)]

end CollatzLocal.Narrow
end
