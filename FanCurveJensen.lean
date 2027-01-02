module
public import FanCurveBase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace CollatzLocal.TritCube.Path.Fan
namespace CurveAux

abbrev b : ℝ := 696/1000

theorem scaled_mem (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    b*x ∈ Set.Ioo (-1 : ℝ) 1 := by
  constructor <;> dsimp [b] <;> linarith [hx.1, hx.2]

theorem square_lt (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : x^2 < 1 := by
  nlinarith [mul_pos (show 0 < 1+x by linarith [hx.1])
    (show 0 < 1-x by linarith [hx.2])]

def j (x : ℝ) := fanG (b*x) - b^2*x^2/2
def dj (x : ℝ) := b*dG (b*x) - b^2*x

theorem j_deriv (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt j (dj x) x := by
  have h := ((g_deriv (b*x) (scaled_mem x hx)).comp x
    ((hasDerivAt_id x).const_mul b)).sub
    (((hasDerivAt_id x).pow 2).const_mul (b^2) |>.div_const 2)
  convert h using 1
  · funext y
    dsimp [j]
  · dsimp [dj]
    ring

theorem dj_deriv (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt dj (b^2/(1-(b*x)^2)-b^2) x := by
  have h := (((dg_deriv (b*x) (scaled_mem x hx)).comp x
    ((hasDerivAt_id x).const_mul b)).const_mul b).sub
    ((hasDerivAt_id x).const_mul (b^2))
  convert h using 1
  · funext y
    dsimp [dj]
  · ring

end CurveAux
open CurveAux

theorem curve_jensen : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
    (fun x => fanG ((696/1000 : ℝ)*x) - (696/1000 : ℝ)^2*x^2/2) := by
  change ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) j
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := dj)
    (f'' := fun x => b^2/(1-(b*x)^2)-b^2) (convex_Icc _ _)
  · exact ((curve_fanG_continuous.comp (continuous_const.mul continuous_id)).sub
      ((continuous_const.mul (continuous_id.pow 2)).div_const 2)).continuousOn
  · intro x hx
    exact (j_deriv x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact (dj_deriv x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have hs := square_lt (b*x) (scaled_mem x (interior_subset hx))
    have hd : 0 < 1-(b*x)^2 := by linarith
    have hh : 0 ≤ b^2 * (b*x)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact sub_nonneg.mpr ((le_div_iff₀ hd).mpr (by nlinarith))

#print axioms curve_jensen
#print axioms curve_nonneg
end CollatzLocal.TritCube.Path.Fan
