module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A fourth-order upper bound on the whole symmetric mask interval. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Set
set_option maxHeartbeats 1600000

private def remainder (u t : ℝ) : ℝ :=
  t*u - (t*u)^2/2 + (t*u)^3/3 - (t*u)^4/6 - Real.log (1 + t*u)

private theorem rem_deriv {u t : ℝ} (h : 0 < 1+t*u) :
    HasDerivAt (remainder u) (t^3*u^4*(1-2*t*u)/(3*(1+t*u))) t := by
  have ht := (hasDerivAt_id' t).mul_const u
  have hd := (((ht.sub ((ht.fun_pow 2).div_const 2)).add
    ((ht.fun_pow 3).div_const 3)).sub ((ht.fun_pow 4).div_const 6)).sub
    ((ht.const_add 1).log h.ne')
  convert! hd using 1
  norm_num
  field_simp
  ring

theorem log_quartic {u : ℝ} (hu : |u| ≤ 1/2) :
    Real.log (1+u) ≤ u-u^2/2+u^3/3-u^4/6 := by
  have bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      0 < 1+t*u ∧ 0 ≤ 1-2*t*u := by
    have hm := mul_le_mul ht.2 hu (abs_nonneg _) zero_le_one
    rw [← abs_of_nonneg ht.1,←abs_mul] at hm
    obtain ⟨ha,hb⟩ := abs_le.mp hm
    constructor <;> linarith
  have hmono : MonotoneOn (remainder u) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun _ ht => (rem_deriv (bounds ht).1).continuousAt.continuousWithinAt
    · exact fun _ ht =>
        (rem_deriv (bounds (interior_subset ht)).1).differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨ha,hb⟩ := bounds (interior_subset ht)
    rw [(rem_deriv ha).deriv]
    have ht0 := (interior_subset ht).1
    exact div_nonneg (mul_nonneg (by positivity) hb) (by positivity)
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  norm_num [remainder] at h
  exact h

#print axioms log_quartic
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
