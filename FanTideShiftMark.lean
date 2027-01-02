module
public import FanTideShiftPoly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform scaled estimate on a mark. Only two ranges of the following potential are needed. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Scale
open Quart
set_option maxHeartbeats 2600000

def slope (b : Bool) : ℝ := if b then 1.014 else 1
def limit (b : Bool) : ℝ := if b then 5.75 else 4

theorem root_nn (u : ℝ) : 0 ≤ fourth u := Real.sqrt_nonneg _

private theorem mark_log (u : ℝ) (hu : 0 ≤ u) :
    Real.log (1+u/2)*Real.sqrt (1+u/2) ≤ u/2 := by
  let y := Real.sqrt (1+u/2)
  have hp : 0 < y := by unfold y; positivity
  have he : y^2=1+u/2 := Real.sq_sqrt (by positivity)
  have ht : 1 ≤ y := by simpa [y] using Real.sqrt_le_sqrt (show 1 ≤ 1+u/2 by linarith)
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg ht)
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_log hp] at h
  have hw : Real.log y=Real.log (1+u/2)/2 := Real.log_sqrt (by positivity)
  have hv := mul_le_mul_of_nonneg_right h hp.le
  have hi : y⁻¹*y=1 := inv_mul_cancel₀ hp.ne'
  change Real.log (1+u/2)*y ≤ u/2
  rw [hw] at hv
  linarith only [hv,he,hi]

private theorem restore (u z b : ℝ) (hu : 0 ≤ u) (hz : 0 < z) (hb : 0 ≤ b)
    (he : z^4*(2+u)=3)
    (hp : (3-2*z^4)^3 ≤ 36 * 0.6931^4 * z^4 * b^4) :
    lg (1+u/2) ≤ fourth u * b := by
  let y := Real.sqrt (1+u/2)
  have hy : 0 < y := by unfold y; positivity
  have hy2 : y^2=1+u/2 := Real.sq_sqrt (by positivity)
  have hstart : u^3 ≤ 16 * 0.6931^4 * y^4 * b^4 := by
    apply le_of_mul_le_mul_right _ (pow_pos hz 12)
    calc
      _ = (3-2*z^4)^3 := by rw [show (3-2*z^4)=u*z^4 by linarith only [he]]; ring
      _ ≤ 36 * 0.6931^4 * z^4 * b^4 := hp
      _ = _ := by
        have h2 : 2*y^2*z^4=3 := by rw [hy2]; linarith only [he]
        calc
          _ = 4 * (3:ℝ)^2 * 0.6931^4 * z^4 * b^4 := by ring
          _ = _ := by rw [← h2]; ring
  have hn : 0 ≤ fourth u := root_nn _
  have hh : u ≤ 2 * 0.6931 * y * fourth u * b := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    calc
      _ = u^3 * u := by ring
      _ ≤ 16 * 0.6931^4 * y^4 * b^4 * u := mul_le_mul_of_nonneg_right hstart hu
      _ = _ := by simp only [mul_pow,fourth_pow hu]; ring
  rw [lg,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  apply le_of_mul_le_mul_right _ hy
  apply (mark_log u hu).trans
  have ha := mul_le_mul_of_nonneg_right
    (show (0.6931:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
    (show 0 ≤ y * fourth u * b by positivity)
  linarith only [ha,hh]

theorem mark (u v : ℝ) (b : Bool) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ limit b) :
    lg (1+u/2) + fourth (3*u/(2+u))*v ≤ fourth u * (0.590+slope b*v) := by
  let z := fourth (3/(2+u))
  have he : z^4*(2+u)=3 := by
    rw [show z^4=3/(2+u) from fourth_pow (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  have hn : 0 ≤ z := root_nn _
  have hl : 1 ≤ z := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) hn
    rw [one_pow,show z^4=3/(2+u) from fourth_pow (by positivity)]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hr : z ≤ 1.107 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    rw [show z^4=3/(2+u) from fourth_pow (by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlw := restore u z (4.590-4*z) hu (by linarith) (by linarith) he (poly_low z hl hr)
  have hhi := restore u z (6.4205-5.75*z) hu (by linarith) (by linarith) he (poly_high z hl hr)
  have hs : fourth (3*u/(2+u)) = fourth u*z := by
    rw [show 3*u/(2+u)=u*(3/(2+u)) by ring]
    unfold z fourth
    rw [Real.sqrt_mul hu,Real.sqrt_mul (Real.sqrt_nonneg _)]
  rw [hs]
  have hf := root_nn u
  have ht : lg (1+u/2) ≤ fourth u * 0.590 := by
    exact hlw.trans (mul_le_mul_of_nonneg_left (by linarith) hf)
  cases b <;> norm_num [slope,limit] at hv' ⊢
  · linarith only [hlw,mul_nonneg hf (mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hl))]
  · rcases le_total z 1.014 with h|h
    · linarith only [ht,mul_nonneg hf (mul_nonneg hv (sub_nonneg.mpr h))]
    · linarith only [hhi,mul_nonneg hf (mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr h))]

#print axioms mark
end CollatzLocal.TritCube.Path.Fan.Tide.Scale
end
end
