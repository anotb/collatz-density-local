module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scales and costs for a one- or two-bit split

The logarithmic correction to the variance covers the passage from a
split at scale m to the recombined scale m+b. All digit costs are in
marks, with the two integer bounds stored in thousandths.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

noncomputable section

def sigma (m : ℕ) : ℝ := Real.sqrt ((m : ℝ) + 4 + 2 * Real.log ((m : ℝ) + 1)) / 2

theorem sigma_pos (m : ℕ) : 0 < sigma m := by
  have hl : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by simp)
  unfold sigma
  positivity

theorem sigma_sq (m : ℕ) :
    4 * sigma m ^ 2 = (m : ℝ) + 4 + 2 * Real.log ((m : ℝ) + 1) := by
  have hl : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by simp)
  rw [sigma, div_pow, Real.sq_sqrt (by positivity)]
  ring

private theorem log_increment (m b : ℕ) :
    (b : ℝ) / ((m : ℝ) + b + 1) ≤ Real.log ((m : ℝ) + b + 1) - Real.log ((m : ℝ) + 1) := by
  have h := Real.log_le_sub_one_of_pos
    (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / ((m : ℝ) + b + 1))
  rw [Real.log_div (by positivity) (by positivity),
    show ((m : ℝ) + 1) / ((m : ℝ) + b + 1) - 1 = -((b : ℝ) / ((m : ℝ) + b + 1)) by
      field_simp
      ring] at h
  linarith only [h]

/-- Reserve b/4 in the squared scale at the inner precision. -/
theorem sigma_variance (m : ℕ) {b : ℕ} (hb : b ≤ 2) :
    (b : ℝ) ≤ 4 * sigma m ^ 2 * (1 - (sigma m / sigma (m + b)) ^ 2) := by
  have hb' : (b : ℝ) ≤ 2 := by exact_mod_cast hb
  have hmul : (4 * sigma m ^ 2) ^ 2 ≤
      (4 * sigma m ^ 2 - b) * (4 * sigma (m + b) ^ 2) := by
    by_cases hx : m = 0 ∧ b = 2
    · obtain ⟨rfl,rfl⟩ := hx
      rw [sigma_sq, sigma_sq]
      norm_num
      linarith only [Real.log_three_gt_d9]
    let M : ℝ := (m : ℝ) + b + 1
    have hm : 0 < M := by unfold M; positivity
    have hs : M ≤ 4 * sigma m ^ 2 - b := by
      rw [sigma_sq]
      unfold M
      by_cases hm0 : m = 0
      · have hb₁ : (b : ℝ) ≤ 1 := by exact_mod_cast (show b ≤ 1 by omega)
        linarith only [hb₁, Real.log_nonneg (by simp : (1 : ℝ) ≤ (m : ℝ) + 1)]
      have hh : (2 : ℝ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast (show 2 ≤ m + 1 by omega)
      linarith only [hb', Real.log_two_gt_d9, Real.log_le_log (by norm_num) hh]
    have hi : 4 * sigma m ^ 2 + b + 2 * ((b : ℝ) / M) ≤ 4 * sigma (m + b) ^ 2 := by
      rw [sigma_sq, sigma_sq, Nat.cast_add]
      unfold M
      linarith only [log_increment m b]
    have hh := mul_le_mul_of_nonneg_left hi (hm.le.trans hs)
    have hh' := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (b : ℝ) / M)
    rw [mul_div_cancel₀ _ hm.ne'] at hh'
    have h₂ := mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg b)
    linarith only [hh, hh', h₂]
  have hp := sigma_pos (m + b)
  rw [div_pow]
  field_simp
  linarith only [hmul]

def costHi (d : ℕ) : ℕ := min 1850 (1414 + 66 * d / 100)

def costLo (d : ℕ) : ℕ := max 1000 (costHi d - d)

def cost (b d e i j : ℕ) : ℝ :=
  if i = j then 0 else if b = 1 then 1 else if j = (i + e) % 4 then
    (costHi d : ℝ) / 1000 else (costLo d : ℝ) / 1000

theorem cost_int {d : ℕ} (hd : d ≤ 661) :
    1000 ≤ costLo d ∧ costLo d ≤ costHi d ∧ costHi d ≤ 1850 ∧
      200 * costLo d + 103 * costHi d ≤ 303 * 1414 := by
  unfold costLo costHi
  omega

theorem cost_limits {d : ℕ} (hd : d ≤ 661) :
    1 ≤ (costLo d : ℝ) / 1000 ∧ (costLo d : ℝ) / 1000 ≤ (costHi d : ℝ) / 1000 ∧
      (costHi d : ℝ) / 1000 ≤ 185 / 100 ∧
      (costLo d : ℝ) / 1000 + 515 / 1000 * ((costHi d : ℝ) / 1000) ≤
        1515 / 1000 * Real.sqrt 2 := by
  obtain ⟨ha,hab,hb,hs⟩ := cost_int hd
  have h₁ : (1000 : ℝ) ≤ costLo d := by exact_mod_cast ha
  have h₂ : (costLo d : ℝ) ≤ costHi d := by exact_mod_cast hab
  have h₃ : (costHi d : ℝ) ≤ 1850 := by exact_mod_cast hb
  have h₄ : (200 : ℝ) * costLo d + 103 * costHi d ≤ 303 * 1414 := by exact_mod_cast hs
  have h₅ : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃],
    by linarith only [h₄, h₅]⟩

@[simp] theorem cost_diag (b d e i : ℕ) : cost b d e i i = 0 := by simp [cost]

theorem cost_edge {b d e i j : ℕ} (hd : d ≤ 661) (hij : i ≠ j) :
    1 ≤ cost b d e i j ∧ cost b d e i j ≤ 2 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := cost_limits hd
  rw [cost, ite_eq_right hij]
  split_ifs <;> constructor <;> linarith

theorem cost_triangle (b d e i j k : ℕ) (hd : d ≤ 661) :
    cost b d e i k ≤ cost b d e i j + cost b d e j k := by
  by_cases hij : i = j
  · subst j
    simp
  by_cases hjk : j = k
  · subst k
    simp
  have h₁ := (cost_edge (b := b) (e := e) hd hij).1
  have h₂ := (cost_edge (b := b) (e := e) hd hjk).1
  by_cases hik : i = k
  · subst k
    rw [cost_diag]
    linarith
  linarith only [h₁, h₂, (cost_edge (b := b) (e := e) hd hik).2]

end
end CollatzLocal.Narrow.Gauss
end
