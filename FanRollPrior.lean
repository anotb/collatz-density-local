module
public import FanRollInfo
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A telescoping turn prior

If the binary interval is at most twice the trit period and S is the
numerator divided by the binary scale, then j+1 ≤ 2(1+S) and
j+2 ≤ 3(1+S). The price is at most lg 6 + 2 lg(1+S).
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Roll
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

def turnPrior (j : ℕ) : ℝ := 1 / (((j:ℝ)+1) * (j+2))

theorem turnPrior_valid : Prior turnPrior := by
  have hp (j : ℕ) : 0 < turnPrior j := by unfold turnPrior; positivity
  refine ⟨hp,?_⟩
  intro s
  let n := s.sup id + 1
  have sub : s ⊆ range n := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))
  have he (j : ℕ) : turnPrior j = 1 / ((j:ℝ)+1) - 1 / (((j+1:ℕ):ℝ)+1) := by
    rw [turnPrior,Nat.cast_succ,add_assoc,show (1:ℝ)+1 = 2 by norm_num]
    field_simp
    ring
  calc
    _ ≤ ∑ j ∈ range n, turnPrior j :=
      sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (hp j).le)
    _ = 1 / ((0:ℕ)+1:ℝ) - 1 / ((n:ℝ)+1) := by
      simp only [he]
      exact sum_range_sub' (fun j => 1/((j:ℝ)+1)) n
    _ ≤ 1 := by simp only [Nat.cast_zero,zero_add,div_one]; exact sub_le_self _ (by positivity)

private theorem price_eq (j : ℕ) :
    -lg (turnPrior j) = lg (((j:ℝ)+1)*(j+2)) := by
  rw [turnPrior,one_div,lg,Real.log_inv,neg_div,neg_neg]
  rfl

private theorem mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_nonneg (by norm_num))

theorem turnPrior_price (j : ℕ) : -lg (turnPrior j) ≤ 2*lg ((j:ℝ)+1)+1 := by
  rw [price_eq,lg_mul (by positivity) (by positivity)]
  have h := mono (show 0 < (j:ℝ)+2 by positivity)
    (show (j:ℝ)+2 ≤ 2*(j+1) by linarith only [Nat.cast_nonneg (α:=ℝ) j])
  rw [lg_mul (by norm_num) (by positivity),lg_two] at h
  linarith only [h]

theorem turn_cost_sharp (x t l : ℕ) (w : List Bool) (hl : 2^t ≤ 2*3^l) :
    -lg (turnPrior (turns l t (x,w))) ≤ lg 6 + 2*lg (1 + (num w:ℝ)/2^t) := by
  let S := (num w:ℝ) / 2^t
  have hs : 0 ≤ S := by unfold S; positivity
  have hr : (2:ℝ)^t/3^l ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hl
  have ht : (turns l t (x,w):ℝ) + 1 ≤ 2*(1+S) :=
    (Fan.turn_cost x t l w).trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right hr hs) 2).trans_eq (by ring))
  have hu : (turns l t (x,w):ℝ) + 2 ≤ 3*(1+S) := by linarith only [hs,ht]
  rw [price_eq]
  have hx := mono (by positivity) (mul_le_mul ht hu (by positivity) (by positivity))
  rw [show 2*(1+S)*(3*(1+S)) = 6*(1+S)^2 by ring, lg_mul (by norm_num : (6:ℝ) ≠ 0) (by positivity),
    lg_pow,Nat.cast_ofNat] at hx
  exact hx

theorem turn_cost (x t l : ℕ) (w : List Bool) (hl : 2^t ≤ 2*3^l) :
    -lg (turnPrior (turns l t (x,w))) ≤ 5 + 2*lg (1 + (num w:ℝ)/2^t) := by
  have h := mono (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 2^5)
  rw [lg_pow,lg_two,Nat.cast_ofNat,mul_one] at h
  exact (turn_cost_sharp x t l w hl).trans (add_le_add_left h _)

theorem mean_turns_le {q : Kernel} (h : Fair q) (x t l : ℕ) (hl : 2^t ≤ 2*3^l)
    (S : ℝ) (cap : mean q x t (fun u => lg (1 + (num u:ℝ)/2^t)) ≤ S) :
    mean q x t (fun u => -lg (turnPrior (turns l t (x,u)))) ≤ lg 6 + 2*S := by
  refine (expected_mono h (g:=fun u => lg 6 + 2*lg (1+(num u:ℝ)/2^t))
    (fun u _ _ => turn_cost_sharp x t l u hl)).trans ?_
  rw [expected_add,expected_const h,expected_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left cap (by norm_num)) _

theorem mean_from_first {q : Kernel} (h : Fair q) (x t l : ℕ) (hl : 2^t ≤ 2*3^l)
    (S : ℝ) (cap : mean q x t (fun u => (num u:ℝ)/2^t) ≤ S) :
    mean q x t (fun u => -lg (turnPrior (turns l t (x,u)))) ≤ lg 6 + 2*lg (1+S) := by
  have hs : 0 ≤ S := le_trans
    (sum_nonneg fun u _ => mul_nonneg (prob_nn h x u) (by positivity)) cap
  apply mean_turns_le h x t l hl
  refine mean_lg_cap h x t (fun u => 1+(num u:ℝ)/2^t)
    (fun _ _ => by positivity) (1+S) (by positivity) ?_
  rw [expected_add,expected_const h]
  exact add_le_add_right cap _

#print axioms turnPrior_valid
#print axioms turnPrior_price
#print axioms turn_cost
#print axioms mean_turns_le
#print axioms mean_from_first
end CollatzLocal.TritCube.Path.Fan.Roll
end
end
