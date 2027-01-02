module
public import FanGaleHistoryPrice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The bill for observing the intermediate trits under the mask law. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
open scoped Classical
set_option maxHeartbeats 1850000

variable {b J R : ℕ}


private theorem mean_extra {x : ℕ} (hu : x%3 ≠ 0)
    (hE : topRank J ≤ (1/100:ℝ)*(329/320:ℝ)^(R-5)) (hr : 605 ≤ R) :
    mean maskLaw x J (fun w => extra 600 (R+595) (rank w)) ≤ 24*(1/100) := by
  have h := (mask_rank_exact x J hu).trans hE
  have he (k : ℕ) :
      extra 600 (R+595) k = (24/(329/320:ℝ)^(R-5))*(329/320:ℝ)^k := by
    rw [extra,show R+595-600 = R-5 by omega]
    ring
  simp only [he,expected_mul]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem bill {A : Finset ℕ} (hA : A.Nonempty)
    (hx : ∀ x ∈ A, x%243 = 146) (r : ℕ → ℕ)
    (hj : 2^J ≤ 3^R) (hjr : 3^R ≤ 3*2^J) (hcap : J ≤ 31000)
    (hE : topRank J ≤ (1/100:ℝ)*(329/320:ℝ)^(R-5)) (hr : 605 ≤ R) :
    joint maskLaw A J (fun a => Real.log (QMass A maskLaw a / ticket A r b J R a))
      ≤ history A r b J + 32 * Real.log 2 := by
  let cost : Item → ℝ := fun a =>
    24 + 2*lg (1+(num a.2:ℝ)/2^J) + extra 600 (R+595) (rank a.2)
  have hcost : joint maskLaw A J cost ≤ 32 := by
    refine joint_le hA fun x h => ?_
    simp only [cost,expected_add,expected_const maskFair,expected_mul]
    linarith only [mask_shift146 x J (hx _ h),mean_extra (mask146_unit (hx _ h)) hE hr]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcancel (z : ℝ) : lg z * Real.log 2 = Real.log z :=
    div_mul_cancel₀ _ hlog.ne'
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right hcost hlog.le)
    (history A r b J))
  unfold history
  simp only [joint_live maskFair R,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hm,hs⟩ := live_good maskFair ha
  have hp := path_price A r b hm (mask146_unit (hx _ hm)) hs hj hjr hcap hr
  have h1 := mul_le_mul_of_nonneg_right hp hlog.le
  rw [add_mul,hcancel,hcancel] at h1
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left h1 (live_mass ha).le

#print axioms bill
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
