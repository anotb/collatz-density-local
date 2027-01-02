module
public import FanTideRootRates
public import FanTideRootCharge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A single affine test controls every word length and every unit lift. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 150000

def RootCap (V : ℕ → ℕ) : Prop := ∀ x : ℕ, x%3 ≠ 0 →
  1000000000 ≤ V x ∧ V x ≤ 1343000000 ∧
    rootCoeff (x%729) false * V (move x false) + rootCoeff (x%729) true * V (move x true) ≤
      949849900 * V x

variable {V : ℕ → ℕ}

theorem RootCap.row (hv : RootCap V) (x : ℕ) (hx : x%3 ≠ 0) :
    maskLaw x false * (maskRoot x false * V (move x false)) +
    maskLaw x true * (maskRoot x true * V (move x true)) ≤
      (9498499/10000000:ℝ) * V x := by
  have h : (rootCoeff (x%729) false:ℝ) * V (move x false) +
      (rootCoeff (x%729) true:ℝ) * V (move x true) ≤ 949849900 * (V x:ℝ) := by
    exact_mod_cast (hv x hx).2.2
  rw [← mul_assoc,← mul_assoc (maskLaw x true)]
  refine (add_le_add (mul_le_mul_of_nonneg_right (rootCoeff_le x false hx) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (rootCoeff_le x true hx) (Nat.cast_nonneg _))).trans ?_
  linarith only [h]

theorem RootCap.mean_le (hv : RootCap V) (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (edgeProduct maskRoot x) ≤ (9498499/10000000:ℝ)^t * (1343/1000) := by
  have hlow (y : ℕ) (hy : y%3 ≠ 0) : (1000000000:ℝ) ≤ V y := by
    exact_mod_cast (hv y hy).1
  have ht := mean_product_le maskFair maskRoot (fun y => V y) 1000000000
    (9498499/10000000) (by norm_num) (by norm_num) hlow
    (fun y e _ _ => maskRoot_nn y e) hv.row x t hx
  have hhigh : (V x:ℝ) ≤ 1343000000 := by exact_mod_cast (hv x hx).2.1
  refine ht.trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hhigh]

#print axioms RootCap.row
#print axioms RootCap.mean_le
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
