module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local budget for truncation of the inverse tree

At a split, only the second child uses an odd step. The entropy gained
by splitting the mass pays for that step. The last term at an exhausted
leaf costs at most 1/X, so the sum over distinct leaves costs at most 1.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Real

private theorem log_lower : 5.35 ≤ log 220 := by
  have h := log_le_log (by positivity : (0 : ℝ) < 2 ^ 31)
    (by norm_num : (2 : ℝ) ^ 31 ≤ 220 ^ 4)
  rw [log_pow, log_pow] at h
  push_cast at h
  linarith only [h, log_two_gt_d9]

theorem split_entropy {q : ℝ} (hq : 1 / 220 ≤ q) (hu : q < 1) :
    0.0285 * (1 - q) ≤ -(q * log q) - (1 - q) * log (1 - q) := by
  let a := (1 - q) * 220 / 219
  have ha : 0 ≤ a := by unfold a; linarith only [hu]
  have hb : 0 ≤ 1 - a := by unfold a; linarith only [hq]
  have h := convexOn_mul_log.2
    (show (1 / 220 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) ha hb (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show a * (1 / 220) + (1 - a) * 1 = q by unfold a; ring] at h
  dsimp only at h
  rw [log_one, one_div, log_inv] at h
  have h₁ := mul_le_mul_of_nonneg_left log_lower ha
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (sub_pos.mpr hu))
    (sub_nonneg.mpr hu.le)
  have h₃ := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hu.le)
  unfold a at h h₁
  linarith only [h, h₁, h₂, h₃, hu]

/-- The argument j counts odd steps still available. -/
noncomputable def budget (X j : ℕ) (m : ℝ) : ℝ :=
  0.0285 * j * m - m * log (X * m)

theorem budget_split {X j : ℕ} {m q : ℝ} (hx : 0 < X) (hm : 0 < m)
    (hq : 1 / 220 ≤ q) (hu : q < 1) :
    budget X (j+1) m ≤ budget X (j+1) (m*q) + budget X j (m*(1-q)) := by
  have hq' : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hp : 0 < (X : ℝ) * m := by positivity
  have h := mul_le_mul_of_nonneg_left (split_entropy hq hu) hm.le
  unfold budget
  rw [← mul_assoc (X : ℝ) m q, ← mul_assoc (X : ℝ) m (1-q),
    log_mul hp.ne' hq'.ne', log_mul hp.ne' (sub_pos.mpr hu).ne', Nat.cast_succ]
  linarith only [h]

theorem budget_stop {X j : ℕ} {m : ℝ} (hx : 0 < X) (hm : 0 < m) :
    budget X j m ≤ 0.0285 * j * m + 1 / (X : ℝ) := by
  have hx' : 0 < (X : ℝ) := by positivity
  have hp := mul_pos hx' hm
  have h := mul_le_mul_of_nonneg_left (neg_inv_le_log hp.le) hp.le
  rw [mul_neg, mul_inv_cancel₀ hp.ne'] at h
  unfold budget
  have hh : -(m * log (X * m)) ≤ 1 / (X : ℝ) := by
    rw [le_div_iff₀ hx']
    linarith only [h]
  linarith only [hh]

end CollatzLocal.Narrow
end
