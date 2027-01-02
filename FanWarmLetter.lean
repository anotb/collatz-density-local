module
public import FanSigns
public import FanInitial
public import FanChainDefs
public import FanFigure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read one inverse letter inside a longer word. The marginal price is
controlled before averaging the input over its prefix cohort. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Look.Warm
open Finset

set_option maxHeartbeats 1600000

def letter : ℕ → List Bool → Bool
  | _, [] => false
  | 0, e::_ => e
  | i+1, _::w => letter i w

theorem singleton (i : ℕ) (w : List Bool) (hi : i<w.length) :
    (w.take (i+1)).drop i = [letter i w] := by
  induction i generalizing w with
  | zero =>
    cases w with
    | nil => simp at hi
    | cons e w => simp [letter]
  | succ i ih =>
    cases w with
    | nil => simp at hi
    | cons e w =>
      rw [List.take_succ_cons,List.drop_succ_cons,letter]
      exact ih w (by simpa using hi)

theorem expectation {k : Kernel} (hk : Fair k) (F : Bool → ℝ)
    (x i t : ℕ) (hi : i<t) :
    mean k x t (fun w => F (letter i w)) =
    mean k x i (fun w => k (walk x w) false * F false + k (walk x w) true * F true) := by
  induction i generalizing x t with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      rw [mean_step]
      simp only [letter,expected_const hk]
      simp [mean,words,prob,mass,walk]
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [mean_step,mean_step k x i]
      simp only [letter,walk]
      rw [ih _ t (by omega),ih _ t (by omega)]

theorem warm_eq (F : Bool → ℝ) (x i t : ℕ) (hi : i<t) :
    mean maskLaw x t (fun w => F (letter i w)) =
      expBit b F + (mean maskLaw x i (fun w => maskLaw (walk x w) true) - 152/1000)
        * (F true-F false) := by
  have ht : mean maskLaw x i (fun w => maskLaw (walk x w) false) +
      mean maskLaw x i (fun w => maskLaw (walk x w) true) = 1 := by
    rw [← expected_add]
    simp only [maskFair.total,expected_const maskFair]
  rw [expectation maskFair F x i t hi]
  simp only [mul_comm _ (F false),mul_comm _ (F true),expected_add,expected_mul]
  rw [show mean maskLaw x i (fun w => maskLaw (walk x w) false) =
    1 - mean maskLaw x i (fun w => maskLaw (walk x w) true) by linarith only [ht]]
  norm_num [expBit,probBit,sg,b]
  ring

theorem warm_le (F : Bool → ℝ) (x i t : ℕ) (hx : x%3 ≠ 0) (hi : i<t)
    (hf : |F true-F false| ≤ 1.73) :
    mean maskLaw x t (fun w => F (letter i w)) ≤ expBit b F + 1.73 * initialDelta i := by
  rw [warm_eq F x i t hi]
  apply add_le_add_right
  apply le_of_abs_le
  rw [abs_mul,mul_comm]
  exact mul_le_mul hf (maskInitial x i hx) (abs_nonneg _) (by norm_num)

variable (gap : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
    Real.log (1+b*w) - Real.log (1-b*w) ≤ 1.73*w)

include gap in
private theorem diff_le {z : ℝ} (hz : -1 ≤ z ∧ z ≤ 1) :
    |Real.log (1+b*z) - Real.log (1-b*z)| ≤ 1.73 := by
  have pos (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
      |Real.log (1+b*w) - Real.log (1-b*w)| ≤ 1.73 := by
    have hlo : 0 < 1-b*w := by unfold b; linarith only [h1]
    have hle : 1-b*w ≤ 1+b*w := by unfold b; linarith only [h0]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hlo hle))]
    linarith only [gap w h0 h1,h1]
  rcases le_total 0 z with h|h
  · exact pos z h hz.2
  have hm := pos (-z) (by linarith) (by linarith [hz.1])
  rw [mul_neg,sub_neg_eq_add,←sub_eq_add_neg,abs_sub_comm] at hm
  exact hm

include gap in
theorem signs_le (d : Bool) {z : ℝ} (hz : -1 ≤ z ∧ z ≤ 1) :
    |Real.log (1+sg d*sg true*b*z) - Real.log (1+sg d*sg false*b*z)| ≤ 1.73 := by
  have h := diff_le gap hz
  cases d
  · rw [show 1+sg false*sg true*b*z = 1-b*z by norm_num [sg]; ring,
      show 1+sg false*sg false*b*z = 1+b*z by norm_num [sg],abs_sub_comm]
    exact h
  · rw [show 1+sg true*sg true*b*z = 1+b*z by norm_num [sg],
      show 1+sg true*sg false*b*z = 1-b*z by norm_num [sg]; ring]
    exact h

theorem lg_signs_le (d e : Bool) {z : ℝ} (hz : -1 ≤ z ∧ z ≤ 1) :
    lg (1+sg d*sg e*b*z) ≤ 0.8 := by
  have h : 0 < 1+sg d*sg e*b*z ∧ 1+sg d*sg e*b*z ≤ 1696/1000 := by
    cases d <;> cases e <;> norm_num [sg,b] <;> constructor <;> linarith only [hz.1,hz.2]
  have hp := Cash.power_lg (i:=5) (j:=4) h.1
    ((pow_le_pow_left₀ h.1.le h.2 5).trans (by norm_num))
  norm_num at hp
  linarith only [hp]

#print axioms warm_le
#print axioms signs_le
#print axioms lg_signs_le

end CollatzLocal.TritCube.Path.Fan.Look.Warm
end
end
