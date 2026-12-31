module
public import D37DeltaOctType
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise certificates for centered Gaussian second moments on a normalized interval. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
namespace Tilt
open Real

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def c (l : ℝ) := 0.18*l - 0.04*l^2
def w (l h t : ℝ) := exp (l*t - h*t^2)

variable {l h t r a : ℝ}

private theorem center (hl : 0 ≤ l) (hu : l ≤ 1) :
    0 ≤ c l ∧ c l ≤ 0.14 ∧ c l ^ 2 ≤ 0.0324*l^2 := by
  have hc : 0 ≤ c l := by unfold c; linarith only [hl,mul_nonneg hl (sub_nonneg.mpr hu)]
  have hd : c l ≤ 0.18*l := by unfold c; linarith only [sq_nonneg l]
  refine ⟨hc, ?_, ?_⟩
  · unfold c
    linarith only [hu,sq_nonneg (1-l)]
  · linarith only [pow_le_pow_left₀ hc hd 2]

private theorem exp_lower (_hl : 0 ≤ l) (hu : l ≤ 1) :
    1 - l + 0.3125*l^2 ≤ exp (-l) := by
  have hx : 0 ≤ 1-l/4 := by linarith only [hu]
  have hc : 1-l/4 ≤ exp (-(l/4)) := by linarith only [add_one_le_exp (-(l/4))]
  calc
    _ ≤ (1-l/4)^4 := by
      linarith only [mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hu), sq_nonneg (l^2)]
    _ ≤ exp (-(l/4))^4 := pow_le_pow_left₀ hx hc 4
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num; ring_nf

private theorem exp_middle (hl : 0 ≤ l) (hu : l ≤ 1)
    (hh : h ≤ 0.06) (ht : |t| ≤ 0.625) :
    exp (-(l*t-h*t^2)) ≤ 1 + |t| + 1.2*|t|^2 := by
  let x := |t| + 0.06*|t|^2
  have h₀ : -(l*t-h*t^2) ≤ x := by
    unfold x
    rw [sq_abs]
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs t) hl,
      mul_le_mul_of_nonneg_right hu (abs_nonneg t),
      mul_le_mul_of_nonneg_right hh (sq_nonneg t)]
  have h₁ : 0 ≤ x := by unfold x; positivity
  have h₂ : x ≤ 1.04*|t| := by
    unfold x
    linarith only [abs_nonneg t,mul_le_mul_of_nonneg_right ht (abs_nonneg t)]
  have hx : |x| ≤ 1 := by rw [abs_of_nonneg h₁]; linarith only [ht,h₂]
  have h₃ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  refine (Real.exp_le_exp.mpr h₀).trans ?_
  have h₄ := pow_le_pow_left₀ h₁ h₂ 2
  unfold x at h₃ h₄ ⊢
  linarith only [h₃,h₄,sq_nonneg |t|]

private theorem middle (hl : 0 ≤ l) (hu : l ≤ 1)
    (hh : h ≤ 0.06) (ht : |t| ≤ 0.625) :
    (t - c l)^2 - 0.64 ≤ (0.96*|t|-0.6)*exp (-(l*t-h*t^2)) := by
  obtain ⟨ha,hb,_⟩ := center hl hu
  have hc : |t-c l| ≤ |t| + 0.14 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ha]
    exact add_le_add le_rfl hb
  have hd := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hd
  apply le_trans _ (mul_le_mul_of_nonpos_left (exp_middle hl hu hh ht)
    (show 0.96*|t|-0.6 ≤ 0 by linarith only [ht]))
  have ht' := abs_nonneg t
  have hg := mul_nonneg (sq_nonneg (|t|-0.38)) (show 0 ≤ |t|+0.1 by positivity)
  linarith only [hd,hg,sq_nonneg |t|,ht']

private theorem right (hl : 0 ≤ l) (hu : l ≤ 1) (hh : 0 ≤ h)
    (hr : 0.625 ≤ t) (ht : t ≤ 1) :
    (t - c l)^2 - 0.64 ≤ (0.96*|t|-0.6)*exp (-(l*t-h*t^2)) := by
  rw [abs_of_nonneg (by linarith only [hr] : 0 ≤ t)]
  have hw : exp (-l) ≤ exp (-(l*t-h*t^2)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left ht hl, mul_nonneg hh (sq_nonneg t)])
  apply le_trans _ (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 0.96*t-0.6 by linarith only [hr]))
  obtain ⟨_,hb,hc⟩ := center hl hu
  have hd : (1-c l)^2-0.64 ≤ 0.36*exp (-l) := by
    unfold c at hc ⊢
    linarith only [hc, exp_lower hl hu, sq_nonneg l]
  have he : exp (-l) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)
  have hf : 0 ≤ 1+t-2*c l-0.96*exp (-l) := by linarith only [hr,hb,he]
  linarith only [hd,mul_nonneg (sub_nonneg.mpr ht) hf]

private theorem left (hl : 0 ≤ l) (hu : l ≤ 1) (hh : 0 ≤ h)
    (hr : t ≤ -0.625) (ht : -1 ≤ t) :
    (t - c l)^2 - 0.64 ≤ (0.96*|t|-0.6)*exp (-(l*t-h*t^2)) := by
  have hz : 0 ≤ -t := by linarith only [hr]
  rw [abs_of_nonpos (by linarith only [hr] : t ≤ 0)]
  have hw : 1+l*(-t) ≤ exp (-(l*t-h*t^2)) := by
    linarith only [add_one_le_exp (-(l*t-h*t^2)), mul_nonneg hh (sq_nonneg t)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 0.96*(-t)-0.6 by linarith only [hr]))
  have hc := (center hl hu).2.2
  have hp := mul_nonneg (show 0 ≤ 1-0.96*l by linarith only [hu])
    (mul_nonneg hz (show 0 ≤ 1+t by linarith only [ht]))
  have hq := mul_nonneg (sq_nonneg l) (show 0 ≤ -t-0.625 by linarith only [hr])
  unfold c at hc ⊢
  linarith only [ht,hc,hp,hq,sq_nonneg l]

theorem small_scalar (hl : 0 ≤ l) (hu : l ≤ 1) (hh : 0 ≤ h)
    (hh' : h ≤ 0.06) (ht : |t| ≤ 1) :
    ((t - c l)^2 - 0.64) * w l h t ≤ 0.96 * |t| - 0.6 := by
  unfold w
  rw [← le_div_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg]
  by_cases hr : |t| ≤ 0.625
  · exact middle hl hu hh' hr
  rcases le_total 0 t with hp | hp
  · rw [abs_of_nonneg hp] at hr ht
    exact right hl hu hh (le_of_not_ge hr) ht
  rw [abs_of_nonpos hp] at hr ht
  exact left hl hu hh (by linarith only [hr]) (by linarith only [ht])


theorem near (hl : 1 ≤ l) (hh : 0 ≤ h) (hh' : h ≤ 0.06)
    (ha : a ≤ 1) (ht : t ≤ a) (hd : a-t ≤ 1) :
    ((t-(a-0.62))^2-0.64)*w l h t ≤ -0.48*w l h (a-1) := by
  have hx : 0.94 ≤ l-h*(t+(a-1)) := by
    linarith only [hl,hh',mul_le_mul_of_nonneg_left (show t+(a-1) ≤ 1 by
      linarith only [ha,ht]) hh]
  have hy : 1+0.94*(1-(a-t)) ≤ exp ((l*t-h*t^2)-(l*(a-1)-h*(a-1)^2)) := by
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hd),
      add_one_le_exp ((l*t-h*t^2)-(l*(a-1)-h*(a-1)^2))]
  have hz : 0.2556+0.24*(a-t) ≤ 0.64-(t-(a-0.62))^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hd)]
  have hp := mul_le_mul hz hy
    (by linarith only [hd] : 0 ≤ 1+0.94*(1-(a-t)))
    (by linarith only [ht,hz] : 0 ≤ 0.64-(t-(a-0.62))^2)
  unfold w
  rw [← div_le_iff₀ (exp_pos _),mul_div_assoc,← exp_sub]
  linarith only [hp,ht,hd,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hd)]

theorem far (hl : 1 ≤ l) (hh : 0 ≤ h) (ha : a ≤ 1)
    (hd : 1 ≤ a-t) (ht : a-t ≤ 2) :
    ((t-(a-0.62))^2-0.64)*w l h t ≤ 0.48*w l h (a-1) := by
  have hx : 1 ≤ l-h*(t+(a-1)) := by
    linarith only [hl,mul_nonpos_of_nonneg_of_nonpos hh
      (show t+(a-1) ≤ 0 by linarith only [ha,hd])]
  have hy : exp (a-t-1) ≤ exp ((l*(a-1)-h*(a-1)^2)-(l*t-h*t^2)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hd)]
  have he : 2.7*(a-t-1) ≤ exp (a-t-1) := by
    rw [show exp (a-t-1) = exp 1 * exp (a-t-2) by rw [← exp_add]; congr 1; ring]
    exact mul_le_mul (by linarith only [exp_one_gt_d9])
      (by linarith only [add_one_le_exp (a-t-2)]) (sub_nonneg.mpr hd) (exp_pos _).le
  unfold w
  rw [← le_div_iff₀ (exp_pos _),mul_div_assoc,← exp_sub]
  linarith only [hy,he,hd,ht,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ht)]

#print axioms small_scalar
#print axioms near
#print axioms far
end Tilt
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
