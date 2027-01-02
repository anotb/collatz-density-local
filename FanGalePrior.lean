module
public import FanGaleDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Equal prices for the first two turns, followed by a telescoping tail. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
open scoped Classical
set_option maxHeartbeats 1850000

def spin (j : ℕ) : ℝ := if j < 2 then 1/4 else 1/((j:ℝ)*(j+1))

theorem spin_valid : Prior spin := by
  have hp (j : ℕ) : 0 < spin j := by
    unfold spin
    split
    · norm_num
    · have hj : 0 < j := by omega
      positivity
  refine ⟨hp,?_⟩
  intro s
  let n := s.sup id + 1
  have sub : s ⊆ range n := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))
  let tail (j : ℕ) : ℝ := if j = 0 then 1 else if j = 1 then 3/4 else 1/(j:ℝ)
  have he (j : ℕ) : spin j = tail j - tail (j+1) := by
    by_cases h : j < 2
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> norm_num [spin,tail]
    have hj : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    simp only [spin,ite_eq_right h,tail,ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j ≠ 1 by omega),ite_eq_right (show j+1 ≠ 0 by omega),
      ite_eq_right (show j+1 ≠ 1 by omega),Nat.cast_succ]
    field_simp
    ring
  calc
    _ ≤ ∑ j ∈ range n, spin j :=
      sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (hp j).le)
    _ = tail 0 - tail n := by
      simp only [he]
      exact sum_range_sub' tail n
    _ ≤ 1 := by
      have hn : 0 ≤ tail n := by unfold tail; split_ifs <;> positivity
      exact sub_le_self (1:ℝ) hn

private theorem spin_cost (x t l : ℕ) (w : List Bool) (hl : 2^t ≤ 2*3^l) :
    -lg (spin (turns l t (x,w))) ≤ 2 + 2*lg (1 + (num w:ℝ)/2^t) := by
  let S := (num w:ℝ) / 2^t
  have hs : 0 ≤ S := by unfold S; positivity
  have hr : (2:ℝ)^t/3^l ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hl
  let j := turns l t (x,w)
  have ht : (j:ℝ) + 1 ≤ 2*(1+S) :=
    (Fan.turn_cost x t l w).trans ((add_le_add_right
      (mul_le_mul_of_nonneg_right hr hs) 2).trans_eq (by ring))
  have bound (d : ℝ) (hd : 0 < d) (hle : d ≤ (2*(1+S))^2) :
      -lg (1/d) ≤ 2 + 2*lg (1 + S) := by
    have hm : lg d ≤ lg ((2*(1+S))^2) :=
      div_le_div_of_nonneg_right (Real.log_le_log hd hle) (Real.log_nonneg (by norm_num))
    rw [lg_pow,lg_mul (by norm_num) (by positivity),lg_two,Nat.cast_ofNat] at hm
    have hi : -lg (1/d) = lg d := by
      rw [one_div,lg,Real.log_inv,neg_div,neg_neg]
      rfl
    rw [hi]
    linarith only [hm]
  change -lg (spin j) ≤ 2 + 2*lg (1 + S)
  unfold spin
  split
  · exact bound 4 (by norm_num) (by nlinarith only [hs,sq_nonneg S])
  · have hj : 0 < j := by omega
    refine bound _ (by positivity) ?_
    rw [sq]
    exact mul_le_mul (le_trans (le_add_of_nonneg_right (by norm_num)) ht) ht
      (by positivity) (by positivity)

theorem spin_le {x t l : ℕ} (hr : x%243=146) (hl : 2^t ≤ 2*3^l) :
    mean maskLaw x t (fun w => -lg (spin (turns l t (x,w)))) ≤ 5.606 := by
  refine (expected_mono maskFair (g:=fun w => 2 + 2*lg (1+(num w:ℝ)/2^t))
    (fun w _ _ => spin_cost x t l w hl)).trans ?_
  rw [expected_add,expected_const maskFair,expected_mul]
  linarith only [mask_shift146 x t hr]

#print axioms spin_valid
#print axioms spin_le
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
