module
public import FanTwinAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact conditional expectations over actual binary prefixes. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

open Local

variable (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ)
def aug (p : ℕ) (u : Bool) := bias A r (i+1) (p + 2^i * bit u)
def credit (x : ℕ) := Local.gain (mult A r i x) (z A r (i+1) x) (peer A r i x) (sg (digit (r x) (i+1)))
def radius (x : ℕ) := rad (mult A r i x) (z A r (i+1) x) (peer A r i x)

theorem radius_le (x : ℕ) : radius A r i x ≤ 1039/100000 := by
  rcases mult_bounds A r i x with ⟨hl,hu⟩
  exact rad_small hl (by linarith) (abs_le.mpr (bias_bounds _ _ _ _))
    (abs_le.mpr (bias_bounds _ _ _ _))

theorem aug_eq (x : ℕ) :
    aug A r i (r x%2^i) (digit (r x) i) = z A r (i+1) x := by
  rw [z,digit_step,aug]

theorem aug_alt (x : ℕ) :
    aug A r i (r x%2^i) (!(digit (r x) i)) = peer A r i x := by
  rw [peer,mul_comm (bit _),aug]

theorem coeff_eq (x : ℕ) :
    coeff (bias A r i (r x%2^i)) (digit (r x) i) = mult A r i x := rfl

theorem credit_avg :
    avg A (fun x => target (z A r i x) (z A r (i+1) x)) ≤ avg A (credit A r i) := by
  have eq := avg_two A r i (fun p d b =>
    Local.gain (coeff (bias A r i p) d) (aug A r i p d) (aug A r i p (!d)) (sg b))
  have et := avg_digit A r i (fun p d => target (bias A r i p) (aug A r i p d))
  simp only [aug_eq,aug_alt,coeff_eq] at eq et
  unfold credit
  refine et.trans_le (LE.le.trans ?_ eq.symm.le)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  exact gain_avg (bias A r i (r x%2^i)) (aug A r i (r x%2^i)) (abs_le.mpr (bias_bounds _ _ _ _))

theorem radius_avg :
    avg A (fun x => radius A r i x ^ 2) ≤
    (1039/100000)^2 * avg A (fun x => z A r (i+1) x ^ 2) := by
  have eq := avg_digit A r i (fun p d =>
    varPay (coeff (bias A r i p) d) (aug A r i p d) (aug A r i p (!d)))
  have ez := avg_digit A r i (fun p d => aug A r i p d ^ 2)
  simp only [aug_eq,aug_alt,coeff_eq,var_avg] at eq ez
  rw [ez]
  refine le_trans ?_ (eq.trans ?_).le
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun x _ => ?_
    have hm := mult_bounds A r i x
    exact rad_sq _ _ hm.1 (hm.2.trans (by norm_num))
  · rw [avg,avg,← mul_sum,mul_div_assoc]

end Twin

end Tide
#print axioms Tide.Twin.radius_avg
#print axioms Tide.Twin.credit_avg
end CollatzLocal.TritCube.Path.Fan
end
end
