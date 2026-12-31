module
public import D37DeltaOctType
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Turning the exceptional cost-three edge into an edge of length two.
The two intermediate digits pay for the change, on both sides of the
Gaussian comparison. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Gauss

set_option maxHeartbeats 1200000

theorem increments {l r A B u v : ℝ} (hl : l ≤ r)
    (h : ∀ x ∈ Set.Icc l r, A*pdf (x+u) ≤ B*pdf (x+v)) :
    A * (cdf (r+u) - cdf (l+u)) ≤ B * (cdf (r+v) - cdf (l+v)) := by
  rcases hl.eq_or_lt with e | e
  · simp [e]
  let f (x : ℝ) := B*cdf (x+v) - A*cdf (x+u)
  let g (x : ℝ) := B*pdf (x+v) - A*pdf (x+u)
  have hd (x : ℝ) : HasDerivAt f (g x) x :=
    ((HasDerivAt.comp_add_const x v (cdf_deriv (x+v))).const_mul B).sub
      ((HasDerivAt.comp_add_const x u (cdf_deriv (x+u))).const_mul A)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g e hc.continuousOn fun x _ => hd x
  have hh : 0 ≤ g x := sub_nonneg.mpr (h x ⟨hx.1.le,hx.2.le⟩)
  rw [he,le_div_iff₀ (sub_pos.mpr e),zero_mul] at hh
  unfold f at hh
  linarith only [hh]

theorem cross {z w a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hda : d*a ≤ 2/3)
    (h : z ≤ w) (hw : w ≤ z+a) :
    pdf (w+2*a)*pdf (z+d) ≤ 4*pdf (w+(d+a))*pdf (z+a) := by
  have he : -((w+2*a)^2)/2 + -((z+d)^2)/2 ≤
      Real.log 2 + Real.log 2 + (-((w+(d+a))^2)/2 + -((z+a)^2)/2) := by
    linarith only [mul_le_mul_of_nonneg_left hw hd,
      mul_nonneg ha.le (sub_nonneg.mpr h),sq_nonneg a,hda,Real.log_two_gt_d9]
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add, Real.exp_log (by norm_num)] at hh
  have ht := mul_le_mul_of_nonneg_left hh (sq_nonneg (Real.sqrt (2 * Real.pi))⁻¹)
  simp only [pdf_eq]
  linarith only [ht]

theorem compareIncrements {x t y a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hda : d*a ≤ 2/3)
    (hx : x ≤ t) (ht : t ≤ y) (hy : y ≤ x+a)
    (he : cdf (y+2*a) - cdf (t+2*a) = 2*(cdf (t+a)-cdf (x+a))) :
    cdf (t+d) - cdf (x+d) ≤ 2*(cdf (y+(d+a))-cdf (t+(d+a))) := by
  rcases hx.eq_or_lt with e | e
  · rw [e,sub_self]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (cdf_strict.monotone (add_le_add_left ht _)))
  have hc (w : ℝ) (hw : w ∈ Set.Icc t y) :
      (cdf (t+d) - cdf (x+d))*pdf (w+2*a) ≤
      (4*(cdf (t+a) - cdf (x+a)))*pdf (w+(d+a)) := by
    have h := increments (A:=pdf (w+2*a)) (B:=4*pdf (w+(d+a))) (u:=d) (v:=a) e.le
      fun z hz => cross ha hd hda (hz.2.trans hw.1) (hw.2.trans (hy.trans (by linarith only [hz.1])))
    linarith only [h]
  have hu := increments ht hc
  rw [he] at hu
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (cdf_strict (show x+a < t+a by linarith only [e])))
  linarith only [hu]

theorem repair {x y a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hda : d*a ≤ 2/3)
    (hx : x < y) (hy : y ≤ x+a) :
    ∃ t ∈ Set.Icc x y,
      cdf (y+2*a) - cdf (t+2*a) = 2*(cdf (t+a)-cdf (x+a)) ∧
      cdf (t+d) - cdf (x+d) ≤ 2*(cdf (y+(d+a))-cdf (t+(d+a))) := by
  let f (r : ℝ) := cdf (r+2*a) + 2*cdf (r+a)
  have hc : Continuous f := (cdf_continuous.comp (continuous_id.add continuous_const)).add
    (continuous_const.mul (cdf_continuous.comp (continuous_id.add continuous_const)))
  have hh : cdf (y+2*a) + 2*cdf (x+a) ∈ Set.Icc (f x) (f y) :=
    ⟨by unfold f; linarith only [cdf_strict.monotone (show x+2*a ≤ y+2*a by linarith only [hx])],
      by unfold f; linarith only [cdf_strict.monotone (show x+a ≤ y+a by linarith only [hx])]⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hx.le hc.continuousOn hh
  unfold f at he
  have hb : cdf (y+2*a) - cdf (t+2*a) = 2*(cdf (t+a)-cdf (x+a)) := by linarith only [he]
  exact ⟨t,ht,hb,compareIncrements ha hd hda ht.1 ht.2 hy hb⟩

#print axioms repair
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
