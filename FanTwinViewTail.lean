module
public import FanTwinViewAtom
public import FanTwinViewCore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A rank tail estimate recovering two trits of precision relative to
the usual Markov estimate at the endpoint of the retained interval. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
set_option maxHeartbeats 1700000

local notation "γ" => (1009290063/1000000000:ℝ)
local notation "γ₀" => (1159748718/1000000000:ℝ)
local notation "β" => (329/320:ℝ)

private theorem short_num (d : ℕ) (hd : d ≤ 4) :
    (1 - ∑ k ∈ range d, atom k) * β^(d+1) ≤ γ^4 := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [sum_range_succ,atom]

private theorem rank_cap (w : List Bool) : rank w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih =>
    have he : bit e ≤ 1 := by cases e <;> decide
    rw [rank,List.length_cons]
    omega

theorem four_tail (x d : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x 4 (fun w => if d ≤ rank w then 1 else 0) * β^(d+1) ≤ γ^4 := by
  by_cases h : ∃ w ∈ words 4, good x w ∧ d ≤ rank w
  · obtain ⟨w,hw,hg,hd⟩ := h
    have hn := (mem_words _ _).mp hw
    have hc : d ≤ 4 := hd.trans ((rank_cap w).trans_eq hn)
    have hm : (∑ k ∈ range d, atom k) ≤
        mean maskLaw x 4 (fun v => if rank v < d then 1 else 0) := by
      have hk (k : ℕ) (hkd : k ∈ range d) :=
        rank_lower hx hg hn k ((mem_range.mp hkd).le.trans hd)
      refine (sum_le_sum hk).trans ?_
      simp only [mean]
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [← mul_sum]
      simp
    have hj : mean maskLaw x 4 (fun v => if rank v < d then 1 else 0) +
        mean maskLaw x 4 (fun v => if d ≤ rank v then 1 else 0) = 1 := by
      rw [← expected_add]
      refine Eq.trans ?_ (mean_one maskFair x 4)
      apply congrArg (mean maskLaw x 4)
      funext v
      rcases lt_or_ge (rank v) d with he|he
      · rw [ite_eq_left he,ite_eq_right (not_le.mpr he),add_zero]
      · rw [ite_eq_right (not_lt.mpr he),ite_eq_left he,zero_add]
    refine le_trans ?_ (short_num d hc)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hm,hj]
  · have hz : mean maskLaw x 4 (fun w => if d ≤ rank w then 1 else 0) ≤ 0 := by
      refine (expected_mono maskFair ?_).trans (expected_const maskFair x 4 0).le
      intro w hw hg
      exact le_of_eq (ite_eq_right (fun hd => h ⟨w,hw,hg,hd⟩))
    exact (mul_nonpos_of_nonpos_of_nonneg hz (by positivity)).trans (by positivity)

private theorem near (x R k : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x 4 (fun w => if R < 79+(k+rank w) then 1 else 0) ≤
      γ^4 / β^(R-77) * β^k := by
  let d := R-78-k
  let F (w : List Bool) : ℝ := if d ≤ rank w then 1 else 0
  have he : (fun w : List Bool => if R < 79+(k+rank w) then (1:ℝ) else 0) = F := by
    funext w
    simp only [F,show R < 79+(k+rank w) ↔ d ≤ rank w by unfold d; omega]
  have hn : 0 ≤ mean maskLaw x 4 F := sum_nonneg fun w _ =>
    mul_nonneg (prob_nn maskFair _ _) (by unfold F; split <;> norm_num)
  rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ β)
    (show R-77 ≤ d+1+k by unfold d; omega)
  rw [pow_add] at hh
  refine (mul_le_mul_of_nonneg_left hh hn).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (four_tail x d hx) (by positivity)

theorem view_tail {j : ℕ} (hj : 75 ≤ j) (x R : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x (j-71) (fun w => if R < 79+rank w then 1 else 0) ≤
      groupTail R j := by
  rw [show j-71=j-75+4 by omega,
    view_split x (j-75) 4 (fun k _ => if R < 79+k then 1 else 0)]
  calc
    _ ≤ mean maskLaw x (j-75) (fun w => γ^4 / β^(R-77) * β^rank w) :=
      expected_mono maskFair (fun w _ hw => near (walk x w) R (rank w) (walk_unit hx hw))
    _ ≤ γ^4 / β^(R-77) * (γ^(j-75)*γ₀) := by
      rw [expected_mul]
      exact mul_le_mul_of_nonneg_left (mask_rank_exact _ _ hx) (by positivity)
    _ = _ := by
      rw [groupTail,show j-71=4+(j-75) by omega,pow_add]
      ring

#print axioms four_tail
#print axioms view_tail
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
