module
public import D37DeltaOctSixLine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Six quadratic inequalities certify the two outer prices and the central price. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
open Real Tilt
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def Valid (q c m p n b : ℝ) : Prop :=
  |c| ≤ 1/4 ∧ 0 ≤ m ∧ b ≤ n ∧
  Line 0 (1/2) c m b 1 (1.016/q) ∧
  Line (-(1/2)) 0 c (-m) b (1.016*q) 1 ∧
  Line (1/2) 1 c m p (1.016/q) (1.064/q^2) ∧
  Line (1/2) 1 c m p (1/q^2) (1/q^2) ∧
  Line (-1) (-(1/2)) c (-m) n (1.064*q^2) (1.016*q) ∧
  Line (-1) (-(1/2)) c (-m) n (min (q^2) 2.718) (min (q^2) 2.718/2)

def charge (m p n b x : ℝ) :=
  m*|x| + b + (if 1/2 < x then p-b else 0) + (if x < -(1/2) then n-b else 0)

variable {l h x q c m p n b : ℝ}

private theorem full (hq : exp (l/2) = q) : exp l = q^2 := by
  rw [← hq,sq,← exp_add,add_halves]

private theorem endpoints (hh : h ≤ 0.06) (hq : exp (l/2) = q) :
    invW l h 0 ≤ 1 ∧ invW l h (1/2) ≤ 1.016/q ∧
    invW l h (-(1/2)) ≤ 1.016*q ∧ invW l h 1 ≤ 1.064/q^2 ∧
    invW l h (-1) ≤ 1.064*q^2 := by
  have hq' := full hq
  have h₁ : exp (h/4) ≤ 1.016 := by
    apply le_trans (Real.exp_le_exp.mpr (show h/4 ≤ 0.015 by linarith only [hh]))
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (by norm_num : |(0.015:ℝ)| ≤ 1))).2
    linarith only [he]
  have h₂ : exp h ≤ 1.064 := by
    apply le_trans (Real.exp_le_exp.mpr hh)
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (by norm_num : |(0.06:ℝ)| ≤ 1))).2
    linarith only [he]
  have hp : 0 < q := (exp_pos _).trans_eq hq
  unfold invW
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp
  · rw [show -(l*(1/2)-h*(1/2)^2) = h/4-l/2 by ring,exp_sub,hq]
    exact div_le_div_of_nonneg_right h₁ hp.le
  · rw [show -(l*(-(1/2))-h*(-(1/2))^2) = h/4+l/2 by ring,exp_add,hq]
    exact mul_le_mul_of_nonneg_right h₁ hp.le
  · rw [show -(l*1-h*1^2) = h-l by ring,exp_sub,hq']
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  · rw [show -(l*(-1)-h*(-1)^2) = h+l by ring,exp_add,hq']
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

private theorem highplus (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hx : x ≤ 1) (hq : exp (l/2) = q) :
    1/q^2 ≤ invW l h x := by
  rw [← full hq,one_div,← exp_neg]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hx hl, mul_nonneg hh (sq_nonneg x)]

private theorem highminus (hh : 0 ≤ h)
    (hx : -1 ≤ x) (hx' : x ≤ 0) (hq : exp (l/2) = q) :
    min (q^2) 2.718 * (-x) ≤ invW l h x := by
  have hr : 0 ≤ -x := neg_nonneg.mpr hx'
  apply le_trans _ (show exp (l*(-x)) ≤ invW l h x from Real.exp_le_exp.mpr
    (by linarith only [mul_nonneg hh (sq_nonneg x)]))
  rcases le_total l 1 with hv | hv
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hr).trans ?_
    have hz : -x ≤ exp (l*(-x)-l) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1+x by linarith only [hx]),
        add_one_le_exp (l*(-x)-l)]
    rw [← full hq]
    apply le_trans (mul_le_mul_of_nonneg_left hz (exp_pos _).le)
    rw [← exp_add,show l+(l*(-x)-l)=l*(-x) by ring]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hr).trans ?_
  have he : 2.718*(-x) ≤ exp 1 * exp (-x-1) :=
    mul_le_mul (by linarith only [exp_one_gt_d9]) (by linarith only [add_one_le_exp (-x-1)])
      hr (exp_pos _).le
  rw [← exp_add] at he
  exact he.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hv hr]))

theorem Valid.price (hf : Valid q c m p n b) (hl : 0 ≤ l)
    (hh : 0 ≤ h) (hh' : h ≤ 0.06) (hq : exp (l/2) = q) (hx : |x| ≤ 1) :
    ((x-c)^2-0.60)*w l h x ≤ charge m p n b x := by
  obtain ⟨hc,_,_,ip,im,ep,fp,em,fm⟩ := hf
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := endpoints hh' hq
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  unfold charge
  by_cases hp : 1/2 < x
  · have he : x = mix (1/2) 1 (2*x-1) := by unfold mix; ring
    have hv : 0 ≤ 2*x-1 := by linarith only [hp]
    have hu : 2*x-1 ≤ 1 := by linarith only [hb]
    have hg : mix (1/q^2) (1/q^2) (2*x-1) ≤ invW l h x := by
      rw [show mix (1/q^2) (1/q^2) (2*x-1) = 1/q^2 by unfold mix; ring]
      exact highplus hl hh hb hq
    rw [ite_eq_left hp, ite_eq_right (by linarith only [hp] : ¬ x < -(1/2)),
      abs_of_nonneg (by linarith only [hp] : 0 ≤ x)]
    exact (segment hh hv hu he (outer fp hv hu he hg) h₁ h₃ ep).trans_eq (by ring)

  rw [ite_eq_right hp,add_zero]
  by_cases hn : x < -(1/2)
  · have he : x = mix (-1) (-(1/2)) (2*x+2) := by unfold mix; ring
    have hv : 0 ≤ 2*x+2 := by linarith only [ha]
    have hu : 2*x+2 ≤ 1 := by linarith only [hn]
    have hg : mix (min (q^2) 2.718) (min (q^2) 2.718/2) (2*x+2) ≤ invW l h x := by
      rw [show mix (min (q^2) 2.718) (min (q^2) 2.718/2) (2*x+2) =
        min (q^2) 2.718*(-x) by unfold mix; ring]
      exact highminus hh ha (by linarith only [hn]) hq
    rw [ite_eq_left hn,abs_of_nonpos (by linarith only [hn] : x ≤ 0)]
    exact (segment hh hv hu he (outer fm hv hu he hg) h₄ h₂ em).trans_eq (by ring)
  rw [ite_eq_right hn,add_zero]
  have hg : |x| ≤ 1/2 := abs_le.mpr ⟨le_of_not_gt hn,le_of_not_gt hp⟩
  rcases le_total 0 x with hz | hz
  · rw [abs_of_nonneg hz]
    exact segment hh (show 0 ≤ 2*x by linarith only [hz])
      (by linarith only [hp]) (by unfold mix; ring) (inner hc hg) h₀ h₁ ip
  rw [abs_of_nonpos hz]
  have hv : 0 ≤ 2*x+1 := by linarith only [hn]
  have hu : 2*x+1 ≤ 1 := by linarith only [hz]
  have he : x = mix (-(1/2)) 0 (2*x+1) := by unfold mix; ring
  exact (segment hh hv hu he (inner hc hg) h₂ h₀ im).trans_eq (by ring)

#print axioms Valid.price
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
end
end
