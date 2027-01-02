module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace CollatzLocal.TritCube.Path.Fan

def fanG (x : ℝ) :=
  ((1+x)*Real.log (1+x)+(1-x)*Real.log (1-x))/2

@[simp] theorem curve_fanG_zero : fanG 0 = 0 := by simp [fanG]

theorem curve_fanG_even (x : ℝ) : fanG (-x) = fanG x := by
  simp only [fanG, sub_neg_eq_add]
  rw [show (1 : ℝ) + -x = 1-x by ring]
  ring

theorem curve_fanG_continuous : Continuous fanG := by
  exact ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const 2

theorem curve_nonneg (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ fanG x := by
  have hp := Real.self_sub_one_le_mul_log (x := 1+x) (by linarith [hx.1])
  have hm := Real.self_sub_one_le_mul_log (x := 1-x) (by linarith [hx.2])
  dsimp [fanG]
  linarith

end CollatzLocal.TritCube.Path.Fan

namespace CollatzLocal.TritCube.Path.Fan
namespace CurveAux

def dG (x : ℝ) := (Real.log (1+x) - Real.log (1-x))/2

theorem g_deriv (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt fanG (dG x) x := by
  have hp : 1+x ≠ 0 := ne_of_gt (by linarith [hx.1])
  have hm : 1-x ≠ 0 := ne_of_gt (by linarith [hx.2])
  have h := (((Real.hasDerivAt_mul_log hp).comp x
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))).add
    ((Real.hasDerivAt_mul_log hm).comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)))).div_const 2
  convert h using 1
  · funext y
    dsimp [fanG]
  · dsimp [dG]
    ring

theorem dg_deriv (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt dG (1/(1-x^2)) x := by
  have hp : 1+x ≠ 0 := ne_of_gt (by linarith [hx.1])
  have hm : 1-x ≠ 0 := ne_of_gt (by linarith [hx.2])
  have h := ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hp).sub
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hm)).div_const 2
  have hn : 1-x^2 ≠ 0 := by
    have hh : 0 < (1+x)*(1-x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
    nlinarith
  convert h using 1
  · funext y
    dsimp [dG]
  · dsimp
    field_simp [hp, hm, hn]
    ring

end CurveAux
end CollatzLocal.TritCube.Path.Fan

#print axioms CollatzLocal.TritCube.Path.Fan.CurveAux.dg_deriv
