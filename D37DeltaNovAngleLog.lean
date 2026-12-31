module
public import D37DeltaNovAngleDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two rounded tangents and the dyadic rescaling of the angular test. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.NovAngle

theorem den_pos {a b : ℕ} (hb : 0 < b) : 0 < den a b := by
  unfold den base
  positivity

private theorem trunc_bound (m n : ℕ) :
    (m : ℝ) - n ≤ ((m - n : ℕ) : ℝ) := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show m ≤ m - n + n by omega)

private theorem tangents {a u : ℕ} (ha : 0 < (a : ℝ)) (hu : 0 < (u : ℝ)) :
    Real.log ((a : ℝ) / u) * (3000000 * u) ≤
      ((min (3000000 * (a - u)) (2000000 * a - 1783602 * u) : ℕ) : ℝ) := by
  rw [Nat.cast_min, le_min_iff]
  constructor
  · calc
      _ ≤ ((a : ℝ) / u - 1) * (3000000 * u) :=
        mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos ha hu)) (by positivity)
      _ = 3000000 * ((a : ℝ) - u) := by field_simp
      _ ≤ 3000000 * ((a - u : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (trunc_bound a u) (by positivity)
      _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat]
  · have h := Real.log_le_sub_one_of_pos
      (show 0 < ((a : ℝ) / u) / (3 / 2) by positivity)
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (show (3 : ℝ) ≠ 0 by norm_num) (by norm_num)] at h
    have h' : Real.log ((a : ℝ) / u) ≤ 2 * ((a : ℝ) / u) / 3 - 1783602 / 3000000 := by
      linarith only [h, Real.log_three_lt_d9, Real.log_two_gt_d9]
    calc
      _ ≤ (2 * ((a : ℝ) / u) / 3 - 1783602 / 3000000) * (3000000 * u) :=
        mul_le_mul_of_nonneg_right h' (by positivity)
      _ = 2000000 * (a : ℝ) - 1783602 * u := by field_simp; ring
      _ ≤ _ := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using trunc_bound (2000000 * a) (1783602 * u)

theorem log_bound {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) :
    Real.log ((a : ℝ) / b) ≤ (num a b : ℝ) / (den a b : ℝ) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast hb.trans_le ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hu : 0 < (base a b : ℝ) := by unfold base; positivity
  have he : Real.log ((a : ℝ) / b) =
      (power a b : ℝ) * Real.log 2 + Real.log ((a : ℝ) / base a b) := by
    rw [Real.log_div ha'.ne' hb'.ne', Real.log_div ha'.ne' hu.ne']
    simp only [base, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul hb'.ne' (by positivity), Real.log_pow]
    ring
  apply (le_div_iff₀ (show 0 < (den a b : ℝ) by exact_mod_cast den_pos (a := a) hb)).mpr
  rw [he, add_mul]
  simp only [den, num, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  apply add_le_add _ (tangents ha' hu)
  calc
    _ = (3000000 * Real.log 2) * ((power a b : ℝ) * base a b) := by ring
    _ ≤ 2079444 * ((power a b : ℝ) * base a b) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.log_two_lt_d9]) (by positivity)
    _ = _ := by ring

#print axioms den_pos
#print axioms log_bound
end CollatzLocal.Narrow.DensityRoute.Port.NovAngle
end
