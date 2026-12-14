module

public import Level.Count.Selection.ProfileChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From squared integer inequalities to the angular budgets

At ordinate z the remaining horizontal price is proportional to
the square root of the remaining squared norm. A diagonal budget
is most expensive at its tangent point. Beyond that point it suffices
to check the left endpoint of the interval.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Cover

open LiftReplay

variable {c W L r d y : ℕ} {b u v z : ℝ}

theorem tight_bound (h : tight c W r = true) (hu : 0 ≤ u) (hc : u ≤ (c : ℝ) / 512) :
    500 * u * Real.sqrt (W : ℝ) ≤ (r : ℝ) := by
  have ht : (1000 * (c : ℝ)) ^ 2 * W ≤ (1024 * (r : ℝ)) ^ 2 := by
    simp only [tight, decide_eq_true_eq] at h
    exact_mod_cast h
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hc 2) (Nat.cast_nonneg W : 0 ≤ (W : ℝ))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (500 * u), Real.sq_sqrt (by positivity)]
  linarith only [ht,hh]

theorem short_bound {p : Profile} {j : ℕ}
    (h : tight c (highScale p) (upperRadius p j) = true) (hu : 0 ≤ u) (hc : u ≤ (c : ℝ) / 512) :
    1000 * u * sigma (highWidth p) ≤ (upperRadius p j : ℝ) := by
  have hh := sigma_short p
  have ha : 2 * sigma (highWidth p) ≤ Real.sqrt (highScale p : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [hh]
  linarith only [tight_bound h hu hc,mul_le_mul_of_nonneg_left ha hu]

private theorem ellipse_bound {a : ℝ} (hL : 0 < L)
    (ht : (1000 * (c : ℝ)) ^ 2 * W * L ≤ 1024 ^ 2 * (a ^ 2 * L + z ^ 2 * W))
    (ha : 0 ≤ a) (hz : z = 500 * v * Real.sqrt (L : ℝ))
    (h : b ^ 2 + v ^ 2 ≤ ((c : ℝ) / 512) ^ 2) :
    500 * b * Real.sqrt (W : ℝ) ≤ a := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have h₁ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (W : ℝ) * L)
  rw [hz, mul_pow (500 * v), Real.sq_sqrt (by positivity)] at ht
  apply le_of_sq_le_sq _ ha
  rw [mul_pow (500 * b), Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ hL'
  linarith only [ht,h₁]

private theorem ellipse_cast (he : ellipse c W L r y = true) :
    (1000 * (c : ℝ)) ^ 2 * W * L ≤ 1024 ^ 2 * ((r : ℝ) ^ 2 * L + (y : ℝ) ^ 2 * W) := by
  simp only [ellipse, decide_eq_true_eq] at he
  exact_mod_cast he

theorem horizontal_bound (hL : 0 < L) (he : ellipse c W L r y = true)
    (hy : (y : ℝ) ≤ z) (hz : z = 500 * v * Real.sqrt (L : ℝ))
    (h : b ^ 2 + v ^ 2 ≤ ((c : ℝ) / 512) ^ 2) :
    500 * b * Real.sqrt (W : ℝ) ≤ (r : ℝ) := by
  refine ellipse_bound hL ?_ (Nat.cast_nonneg r) hz h
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy 2)
    (Nat.cast_nonneg W : 0 ≤ (W : ℝ))
  linarith only [ellipse_cast he,hm]

theorem diagonal_bound (hL : 0 < L) (he : diagonal c W L r y = true)
    (hy : (y : ℝ) ≤ z) (hr : z ≤ r) (hz : z = 500 * v * Real.sqrt (L : ℝ))
    (h : b ^ 2 + v ^ 2 ≤ ((c : ℝ) / 512) ^ 2) :
    500 * b * Real.sqrt (W : ℝ) + z ≤ (r : ℝ) := by
  unfold diagonal at he
  split at he
  · rw [hz]
    have hc : (0 : ℝ) ≤ (c : ℝ) / 512 := by positivity
    exact (cauchy_split hc h).trans (tight_bound he hc le_rfl)
  rename_i hh
  have ht : (r : ℝ) * L ≤ (y : ℝ) * ((W : ℝ) + L) := by
    exact_mod_cast (Nat.le_of_lt (not_le.mp hh))
  have hyr : y ≤ r := by exact_mod_cast (hy.trans hr)
  have he' := ellipse_cast he
  rw [Nat.cast_sub hyr] at he'
  have huv : 0 ≤ (z - y) * (((W : ℝ) + L) * (z + y) - 2 * r * L) := by
    refine mul_nonneg (sub_nonneg.mpr hy) ?_
    linarith only [ht,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (W : ℝ) + L)]
  apply (le_sub_iff_add_le).mp
  exact ellipse_bound hL (by linarith only [he',huv]) (sub_nonneg.mpr hr) hz h

end CollatzLocal.Narrow.Gauss.Cover
end
