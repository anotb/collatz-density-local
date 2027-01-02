module
public import FanPriorLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rank overrun is controlled by a 1.05 moment. The turn bill is
controlled by the normalized numerator, with the exact clock ratio. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
set_option maxHeartbeats 1800000

/-- Up through 20, check the cleared integer inequality. From 20 onward
the right hand side grows by at least one at each step. -/
theorem linear_le_power (n : ℕ) : (n : ℝ) ≤ 8 * (21/20:ℝ)^n := by
  have small (k : ℕ) (hk : k ≤ 20) : (k : ℝ) ≤ 8 * (21/20:ℝ)^k := by
    have test : ∀ j : Fin 21, j.val * 20^j.val ≤ 8 * 21^j.val := by decide +kernel
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast test ⟨k, Nat.lt_succ_of_le hk⟩
  rcases le_total n 20 with hn|hn
  · exact small n hn
  induction n, hn using Nat.le_induction with
  | base => exact small 20 le_rfl
  | succ n hn ih =>
    have he : (20 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,he]

theorem rank_overrun (k m l : ℕ) (hm : m ≤ l) :
    ((k+m-l : ℕ) : ℝ) ≤ 8 / (21/20:ℝ)^(l-m) * (21/20:ℝ)^k := by
  by_cases h : k+m ≤ l
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    positivity
  refine (linear_le_power (k+m-l)).trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_assoc,← pow_add,
    show k+m-l+(l-m) = k by omega]

private theorem mean_linear {q : Kernel} (h : Fair q) (x t : ℕ)
    (F H : List Bool → ℝ) (a b U : ℝ) (ha : 0 ≤ a)
    (point : ∀ u, F u ≤ b + a * H u)
    (cap : mean q x t H ≤ U) : mean q x t F ≤ b + a * U := by
  calc
    _ ≤ ∑ u ∈ words t, prob q x u * (b + a * H u) :=
      sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (point u) (prob_nn h x u))
    _ = b * mean q x t (fun _ => 1) + a * mean q x t H := by
      rw [mean,mean,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      ring
    _ ≤ _ := by
      rw [mean_one h,mul_one]
      exact add_le_add_right (mul_le_mul_of_nonneg_left cap ha) _

theorem mean_overrun_le {q : Kernel} (h : Fair q) (x t m l : ℕ) (hm : m ≤ l)
    (U : ℝ) (cap : mean q x t (fun u => (21/20:ℝ)^(rank u)) ≤ U) :
    mean q x t (fun u => lg 3 * ((rank u+m-l : ℕ) : ℝ)) ≤
      8 * lg 3 * U / (21/20:ℝ)^(l-m) := by
  have hp : 0 ≤ lg 3 := div_nonneg (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num))
  refine le_trans (mean_linear h x t _ _ (lg 3 * (8 / (21/20:ℝ)^(l-m))) 0 U
    (by positivity) ?_ cap) (le_of_eq ?_)
  · intro u
    rw [zero_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (rank_overrun (rank u) m l hm) hp
  · ring

theorem turn_cost (x t l : ℕ) (w : List Bool) :
    (turns l t (x,w) : ℝ) + 1 ≤
      2 + ((2:ℝ)^t / 3^l) * ((num w : ℝ) / 2^t) := by
  have hn : (turns l t (x,w) : ℝ) * 3^l ≤ (num w : ℝ) + 3^l := by
    exact_mod_cast turn_bound l t (x,w)
  have h₁ : (turns l t (x,w) : ℝ) - 1 ≤ (num w : ℝ) / 3^l := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hn]
  rw [show ((2:ℝ)^t / 3^l) * ((num w : ℝ) / 2^t) = (num w : ℝ) / 3^l by field_simp]
  linarith only [h₁]

theorem mean_turns_le {q : Kernel} (h : Fair q) (x t l : ℕ)
    (S : ℝ) (cap : mean q x t (fun u => (num u : ℝ)/2^t) ≤ S) :
    mean q x t (fun u => (turns l t (x,u) : ℝ) + 1) ≤ 2 + ((2:ℝ)^t / 3^l) * S :=
  mean_linear h x t _ _ _ _ S (by positivity) (turn_cost x t l) cap

#print axioms linear_le_power
#print axioms rank_overrun
#print axioms mean_overrun_le
#print axioms turn_cost
#print axioms mean_turns_le
end CollatzLocal.TritCube.Path.Fan
end
end
