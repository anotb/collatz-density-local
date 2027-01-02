module
public import FanCurveBase
public import FanChainDefs

/-! Degree-twenty lower bound for the entropy deficit, including both endpoints. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Scalar
open CurveAux
set_option maxHeartbeats 1800000

def Holds (s c e d h l fee : ℝ) : Prop :=
  ∀ z v : ℝ, |z| ≤ 1 → |v| ≤ 1 →
    s*z^2+c*z^4+e*|z|^3+d*|z| * |v| ≤ h*Forecast.entropyBit z+l*Forecast.entropyBit v+fee

def poly (u : ℝ) : ℝ :=
  u^1/2 + u^2/12 + u^3/30 + u^4/56 + u^5/90 + u^6/132 + u^7/182 + u^8/240 + u^9/306 + u^10/380

private def f (x : ℝ) : ℝ :=
  x^2/2 + x^4/12 + x^6/30 + x^8/56 + x^10/90 + x^12/132 + x^14/182 + x^16/240 + x^18/306 + x^20/380

private def df (x : ℝ) : ℝ :=
  x^1/1 + x^3/3 + x^5/5 + x^7/7 + x^9/9 + x^11/11 + x^13/13 + x^15/15 + x^17/17 + x^19/19

private def residual (x : ℝ) := fanG x - f x
private def dResidual (x : ℝ) := dG x - df x

private theorem f_deriv (x : ℝ) : HasDerivAt f (df x) x := by
  have h := (((((((((((hasDerivAt_id x).pow 2).div_const 2).add
    (((hasDerivAt_id x).pow 4).div_const 12)).add
    (((hasDerivAt_id x).pow 6).div_const 30)).add
    (((hasDerivAt_id x).pow 8).div_const 56)).add
    (((hasDerivAt_id x).pow 10).div_const 90)).add
    (((hasDerivAt_id x).pow 12).div_const 132)).add
    (((hasDerivAt_id x).pow 14).div_const 182)).add
    (((hasDerivAt_id x).pow 16).div_const 240)).add
    (((hasDerivAt_id x).pow 18).div_const 306)).add
    (((hasDerivAt_id x).pow 20).div_const 380)
  convert h using 1
  · funext y
    dsimp [f]
  · dsimp [df]
    ring

private theorem df_deriv (x : ℝ) : HasDerivAt df (x^0 + x^2 + x^4 + x^6 + x^8 + x^10 + x^12 + x^14 + x^16 + x^18) x := by
  have h := (((((((((((hasDerivAt_id x).pow 1).div_const 1).add
    (((hasDerivAt_id x).pow 3).div_const 3)).add
    (((hasDerivAt_id x).pow 5).div_const 5)).add
    (((hasDerivAt_id x).pow 7).div_const 7)).add
    (((hasDerivAt_id x).pow 9).div_const 9)).add
    (((hasDerivAt_id x).pow 11).div_const 11)).add
    (((hasDerivAt_id x).pow 13).div_const 13)).add
    (((hasDerivAt_id x).pow 15).div_const 15)).add
    (((hasDerivAt_id x).pow 17).div_const 17)).add
    (((hasDerivAt_id x).pow 19).div_const 19)
  convert h using 1
  · funext y
    dsimp [df]
  · dsimp
    ring

private theorem dr_deriv (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt dResidual (x^20/(1-x^2)) x := by
  have hd : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  convert (dg_deriv x hx).sub (df_deriv x) using 1
  · funext y
    dsimp [dResidual]
  · field_simp
    ring

private theorem residual_convex : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) residual := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := dResidual)
    (f'' := fun x => x^20/(1-x^2)) (convex_Icc _ _)
  · exact (curve_fanG_continuous.sub (show Continuous f from
      continuous_iff_continuousAt.mpr fun x => (f_deriv x).continuousAt)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact ((g_deriv x hx).sub (f_deriv x)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (dr_deriv x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    apply div_nonneg (by positivity)
    nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]

theorem entropy_lower {x : ℝ} (hx : |x| ≤ 1) : poly (x^2) ≤ Forecast.entropyBit x := by
  have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  have hn : -x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by simpa using hx)
  have he : residual (-x) = residual x := by
    rw [residual, residual, curve_fanG_even]
    unfold f
    ring
  have hz : residual 0 = 0 := by simp [residual, f]
  have ha := residual_convex.2 hx' hn (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2 : ℝ) • x + (1/2 : ℝ) • (-x) = 0 by simp [smul_eq_mul], hz, he] at ha
  simp only [smul_eq_mul, residual] at ha
  change poly (x^2) ≤ fanG x
  rw [show poly (x^2) = f x by unfold poly f; ring]
  linarith only [ha]

#print axioms entropy_lower
end CollatzLocal.TritCube.Path.Fan.Tide.Scalar
end
end
