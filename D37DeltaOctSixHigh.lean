module
public import D37DeltaOctVar
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common center for the eight tilted labels when the linear tilt
is at least one. Two tangent lines to the exponential suffice. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Tilt
open Real Finset

set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

variable {l h t a : ℝ}

private theorem tangent_one {x : ℝ} (hx : 0 ≤ x) : 2.718*x ≤ exp x := by
  rw [show exp x = exp 1 * exp (x-1) by rw [← exp_add]; congr 1; ring]
  exact mul_le_mul (by linarith only [exp_one_gt_d9])
    (by linarith only [add_one_le_exp (x-1)]) hx (exp_pos _).le

private theorem near60 (hl : 1 ≤ l) (hh : 0 ≤ h) (hh' : h ≤ 0.06)
    (ha : a ≤ 1) (ht : t ≤ a) (hd : a-t ≤ 1) :
    ((t-(a-0.635))^2-0.60)*w l h t ≤ -0.465*w l h (a-1) := by
  have hx : 0.94 ≤ l-h*(t+(a-1)) := by
    linarith only [hl,hh',mul_le_mul_of_nonneg_left (show t+(a-1) ≤ 1 by
      linarith only [ha,ht]) hh]
  have hy : exp (0.94*(1-(a-t))) ≤ exp ((l*t-h*t^2)-(l*(a-1)-h*(a-1)^2)) :=
    Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hd)])
  have hz : 0.196775+0.27*(a-t) ≤ 0.60-(t-(a-0.635))^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hd)]
  have hpos : 0 ≤ 0.60-(t-(a-0.635))^2 := by linarith only [hz,ht]
  unfold w
  rw [← div_le_iff₀ (exp_pos _),mul_div_assoc,← exp_sub]
  rcases le_total (a-t) 0.4 with h₀ | h₀
  · have hv := (tangent_one (show 0 ≤ 0.94*(1-(a-t)) by linarith only [hd])).trans hy
    have hp := mul_le_mul hz hv
      (by linarith only [hd] : 0 ≤ 2.718*(0.94*(1-(a-t)))) hpos
    linarith only [hp,ht,h₀,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₀)]
  · have hv := (add_one_le_exp (0.94*(1-(a-t)))).trans hy
    have hp := mul_le_mul hz hv
      (by linarith only [hd] : 0 ≤ 0.94*(1-(a-t))+1) hpos
    linarith only [hp,h₀,hd,mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hd)]

private theorem far60 (hl : 1 ≤ l) (hh : 0 ≤ h) (ha : a ≤ 1)
    (hd : 1 ≤ a-t) (ht : a-t ≤ 2) :
    ((t-(a-0.635))^2-0.60)*w l h t ≤ 0.465*w l h (a-1) := by
  have hx : 1 ≤ l-h*(t+(a-1)) := by
    linarith only [hl,mul_nonpos_of_nonneg_of_nonpos hh
      (show t+(a-1) ≤ 0 by linarith only [ha,hd])]
  have hy : exp (a-t-1) ≤ exp ((l*(a-1)-h*(a-1)^2)-(l*t-h*t^2)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hd)]
  have he := (tangent_one (sub_nonneg.mpr hd)).trans hy
  unfold w
  rw [← le_div_iff₀ (exp_pos _),mul_div_assoc,← exp_sub]
  linarith only [he,hd,ht,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ht)]

theorem high60 {l h a : ℝ} (hl : 1 ≤ l) (hh : 0 ≤ h) (hh' : h ≤ 0.06)
    (ha : a ≤ 1) (t : ℕ → ℝ) (ht : ∀ i < 8, |t i| ≤ a)
    (hn : 4 ≤ ((range 8).filter (fun i => a - t i ≤ 1)).card) :
    ∃ m : ℝ, (∑ i ∈ range 8, ((t i - m)^2 - 0.60) * w l h (t i)) ≤ 0 := by
  let p := fun i => a - t i ≤ 1
  classical
  let v := w l h (a-1)
  have hv : 0 ≤ v := (exp_pos _).le
  have hb (i : ℕ) (hi : i ∈ range 8) :
      ((t i - (a-0.635))^2 - 0.60) * w l h (t i) ≤
        0.465*v - (if p i then 0.93*v else 0) := by
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp (ht i (mem_range.mp hi))
    by_cases hpi : p i
    · rw [ite_eq_left hpi]
      refine (near60 hl hh hh' ha ht₂ hpi).trans_eq ?_
      unfold v
      ring
    rw [ite_eq_right hpi,sub_zero]
    exact far60 hl hh ha (le_of_not_ge hpi) (by linarith only [ha,ht₁])
  refine ⟨a-0.635,le_trans (sum_le_sum hb) ?_⟩
  rw [sum_sub_distrib,← sum_filter,sum_const,card_range,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,Nat.cast_ofNat]
  have hcard : (4:ℝ) ≤ (((range 8).filter p).card : ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right hcard hv]

#print axioms high60
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Tilt
end
