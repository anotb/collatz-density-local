module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A smooth upper bound on the positive part

For an excess x measured at radius R, choose the best slope in [0,1].
The quadratic penalty controls the change in slope when two further
counts are revealed. The resulting signed terms involve only complete
extensions of the appropriate parent generation.
-/

@[expose] public section

namespace CollatzLocal.Gate.Smooth

noncomputable def slope (R x : ℝ) : ℝ := min 1 (max 0 ((x + R) / (2 * R)))

noncomputable def objective (R x a : ℝ) : ℝ := a * x + R * a * (1 - a)

noncomputable def phi (R x : ℝ) : ℝ := objective R x (slope R x)

theorem slope_range (R x : ℝ) : 0 ≤ slope R x ∧ slope R x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

variable {R S a : ℝ}

/-- The loss of any proposed slope dominates the squared difference. -/
theorem loss (hR : 0 < R) (ha : 0 ≤ a) (hb : a ≤ 1) (x : ℝ) :
    objective R x a + R * (a - slope R x)^2 ≤ phi R x := by
  let y := (x + R) / (2 * R)
  have hp : 0 < 2 * R := by linarith
  have hy : y * (2 * R) = x + R := div_mul_cancel₀ _ hp.ne'
  have hs : (a - slope R x) * (x + R - 2 * R * slope R x) ≤ 0 := by
    change (a - min 1 (max 0 y)) * (x + R - 2 * R * min 1 (max 0 y)) ≤ 0
    rcases le_total y 0 with hlo | hlo
    · rw [max_eq_left hlo, min_eq_right zero_le_one]
      have h := mul_nonpos_of_nonpos_of_nonneg hlo hp.le
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [max_eq_right hlo]
    rcases le_total y 1 with hhi | hhi
    · rw [min_eq_right hhi, mul_comm (2 * R) y, hy, sub_self, mul_zero]
    · rw [min_eq_left hhi]
      have h := mul_le_mul_of_nonneg_right hhi hp.le
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold phi objective
  linarith only [hs]

theorem below (hR : 0 < R) (x : ℝ) : x ≤ phi R x := by
  have h := loss hR zero_le_one le_rfl x
  unfold objective at h
  linarith only [h, mul_nonneg hR.le (sq_nonneg (1 - slope R x))]

theorem nonneg (hR : 0 < R) (x : ℝ) : 0 ≤ phi R x := by
  have h := loss hR le_rfl zero_le_one x
  unfold objective at h
  linarith only [h, mul_nonneg hR.le (sq_nonneg (0 - slope R x))]

theorem upper (hR : 0 < R) (x : ℝ) : phi R x ≤ max x 0 + R / 4 := by
  obtain ⟨ha,hb⟩ := slope_range R x
  have h : slope R x * x ≤ max x 0 := by
    rcases le_total x 0 with hx | hx
    · exact (mul_nonpos_of_nonneg_of_nonpos ha hx).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left hx hb).trans (le_max_left _ _)
  unfold phi objective
  linarith only [h, mul_nonneg hR.le (sq_nonneg (2 * slope R x - 1))]

/-- The scaling of a two-block test is that of the first parent. -/
theorem step (hR : 0 < R) (hS : R ≤ S) (x a c : ℝ) :
    phi S (x + a) ≤ phi R x + (S-R) / 4 +
      slope R x * (a+c) - slope S (x+a) * c + (a+c)^2 / (4*R) := by
  let v := slope S (x + a)
  let w := slope R x
  obtain ⟨ha,hb⟩ := slope_range S (x+a)
  have h := loss hR ha hb x
  change objective R x v + R * (v - w)^2 ≤ phi R x at h
  have h₁ : (S-R)*v*(1-v) ≤ (S-R)/4 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hS) (sq_nonneg (2*v-1))]
  have h₂ : (v-w)*(a+c) - R*(v-w)^2 ≤ (a+c)^2 / (4*R) := by
    rw [le_div_iff₀ (by linarith : 0 < 4*R)]
    linarith only [sq_nonneg (a+c - 2*R*(v-w))]
  change objective S (x+a) v ≤ phi R x + (S-R)/4 + w*(a+c) - v*c + (a+c)^2/(4*R)
  unfold objective at h ⊢
  linarith only [h, h₁, h₂]

end CollatzLocal.Gate.Smooth
end
