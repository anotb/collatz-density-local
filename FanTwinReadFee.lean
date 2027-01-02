module
public import FanTwinDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A signed transfer of the common pool between the two guesses. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Prefix Look Forecast Read
open scoped Classical
set_option maxHeartbeats 1850000

variable {A : Finset ℕ} {r : ℕ → ℕ} {i n k Z J y : ℕ} {a : Item} {u v : Bool}

def seats (A : Finset ℕ) (r : ℕ → ℕ) (i k Z J : ℕ) (u : Bool) : ℝ :=
  slots A r (i+1) (nextZ i k Z [u]) J

def ahead (A : Finset ℕ) (r : ℕ → ℕ) (i k Z J y : ℕ) (u : Bool) : ℝ :=
  sg (digit (pin (i+2) (nextZ i k Z [false,u]) J) (i+1)) *
    bias A r (i+1) (pin (i+1) (nextZ i k Z [u]) J) * chi (undo y u)

def adj (n : ℕ) (W C F : Bool → ℝ) (u : Bool) : ℝ :=
  if 72 ≤ n then
    1 + 4/5 * (W (!u) / (W false + W true)) * C (!u) * (F u - F (!u))
  else 1

def fee (A : Finset ℕ) (r : ℕ → ℕ) (i n k Z J y : ℕ) :=
  adj n (seats A r i k Z J) (coin y) (ahead A r i k Z J y)

theorem coin_flip (y : ℕ) (u : Bool) : coin y (!u) = 1 - coin y u := by
  rw [coin,coin,probBit,probBit,sg_not_digit]
  ring

private theorem ahead_abs (A : Finset ℕ) (r : ℕ → ℕ) (i k Z J : ℕ)
    (hy : y%3 ≠ 0) (u : Bool) : |ahead A r i k Z J y u| ≤ 1/2 := by
  have hu : undo y u % 3 ≠ 0 := by
    cases u <;> simp [undo,bit] <;> omega
  have hs (e : Bool) : |sg e| = 1 := by cases e <;> norm_num [sg]
  rw [ahead,abs_mul,abs_mul,hs,one_mul]
  exact (mul_le_mul (abs_le.mpr (bias_bounds _ _ _ _)) (chi_abs hu)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem frac_le {W : Bool → ℝ} (hw : ∀ b, 0 ≤ W b) (b : Bool) :
    W b / (W false + W true) ≤ 1 := by
  apply div_le_one_of_le₀ _ (add_nonneg (hw _) (hw _))
  cases b
  · exact le_add_of_nonneg_right (hw _)
  · exact le_add_of_nonneg_left (hw _)

theorem fee_nonneg (A : Finset ℕ) (r : ℕ → ℕ) (i n k Z J : ℕ)
    (hy : y%3 ≠ 0) (u : Bool) : 0 ≤ fee A r i n k Z J y u := by
  let W := seats A r i k Z J
  let F := ahead A r i k Z J y
  have hw (b : Bool) : 0 ≤ W b := slots_nonneg _ _ _ _ _
  have hf (b : Bool) : |F b| ≤ 1/2 := ahead_abs _ _ _ _ _ _ hy b
  have hc : coin y (!u) ≤ 1 := by rw [coin_flip]; exact sub_le_self _ (coin_pos hy _).le
  have hm : 0 ≤ 4/5 * (W (!u) / (W false + W true)) * coin y (!u) :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (hw _) (add_nonneg (hw _) (hw _))))
      (coin_pos hy _).le
  have hh : 4/5 * (W (!u) / (W false + W true)) * coin y (!u) ≤ 4/5 * 1 * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (frac_le hw _) (by norm_num)) hc
      (coin_pos hy _).le (by norm_num)
  have hd : -1 ≤ F u - F (!u) := by linarith only [(abs_le.mp (hf u)).1,(abs_le.mp (hf (!u))).2]
  change 0 ≤ adj n W (coin y) F u
  rw [adj]
  split
  · linarith only [mul_le_mul_of_nonneg_left hd hm, hh]
  · exact zero_le_one

theorem adj_sum (n : ℕ) (W C F : Bool → ℝ) :
    C false * W false * adj n W C F false + C true * W true * adj n W C F true =
      C false * W false + C true * W true := by
  by_cases h : 72 ≤ n
  · simp only [adj,ite_eq_left h,Bool.not_false,Bool.not_true,div_eq_mul_inv]
    ring
  · simp only [adj,ite_eq_right h,mul_one]

#print axioms fee_nonneg
#print axioms adj_sum

end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
