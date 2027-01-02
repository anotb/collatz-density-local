module
public import FanGaleHistoryBase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite change of measure at the intermediate date. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Gale
open Forecast

private theorem log_test {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    p*s ≤ p*Real.log (p/q) + (q*Real.exp s-p) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < q*Real.exp s/p by positivity)
  rw [Real.log_div (by positivity) hp.ne',Real.log_mul hq.ne' (by positivity),
      Real.log_exp] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub p (_/p),mul_div_cancel₀ _ hp.ne'] at h'
  rw [Real.log_div hp.ne' hq.ne']
  linarith only [h']

theorem earned_le {A : Finset ℕ} {r : ℕ → ℕ} {b J R l : ℕ}
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%3 ≠ 0) (f : Item → ℝ)
    (h : (∑ a ∈ live l J A maskLaw, ticket A r b J R a * Real.exp (f a)) ≤ 1) :
    joint maskLaw A J f ≤
      joint maskLaw A J (fun a => Real.log (QMass A maskLaw a / ticket A r b J R a)) := by
  rw [joint_live maskFair l,joint_live maskFair l]
  have hs : ∀ a ∈ live l J A maskLaw, 0 < ticket A r b J R a :=
    fun a ha => ticket_pos (live_good maskFair ha).1 (live_good maskFair ha).2 hx
  have u := sum_le_sum fun a ha => log_test (live_mass ha) (hs a ha) (f a)
  rw [sum_add_distrib,sum_sub_distrib,live_one maskFair hA l J] at u
  exact u.trans (add_le_of_nonpos_right (sub_nonpos.mpr h))

end Gale

end Tide
#print axioms Tide.Gale.earned_le
end CollatzLocal.TritCube.Path.Fan
end
end
