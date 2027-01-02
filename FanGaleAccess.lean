module
public import FanGaleDefs
public import FanTideGroupRate
public import FanTideTruncate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Only the trits still available at the intermediate date are inspected. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Gale
open Forecast

variable {R J j k : ℕ}
local notation "δ" => (1039/100000:ℝ)
local notation "ρ" => (65305/500000:ℝ)
local notation "γ" => (1009290063/1000000000:ℝ)
local notation "γ₀" => (1159748718/1000000000:ℝ)
local notation "β" => (329/320:ℝ)

private theorem cut_at_rank (hj : 71 ≤ j)
    (hb : ∀ t y : ℕ, 71 ≤ t → y%3 ≠ 0 → |moment 1 t y-ρ| ≤ δ)
    (R k : ℕ) :
    ∃ M : ℕ → ℝ, (∀ z, |M z| ≤ δ) ∧
      ∀ y : ℕ, y%3 ≠ 0 →
        |moment 1 j y - ρ - M (y%3^level R k)| ≤
         (δ * groupTail R j) * β^k := by
  by_cases hk : 77+k ≤ R
  · have ht (x : ℕ) (hx : x%3 ≠ 0) :
        mean maskLaw x (j-71) (fun w => β^rank w) ≤
          (groupTail R j*β^k) * β^(R-77-k) := by
      rw [mul_assoc,← pow_add,show k+(R-77-k) = R-77 by omega]
      exact groupTail_rank _ _ _ hx
    obtain ⟨F,hF⟩ := truncate (R:=level R k) hj
      (by unfold level; omega) (fun y hy => hb 71 y le_rfl hy) ht
    refine ⟨fun z => if |F z| ≤ δ then F z else 0, ?_, ?_⟩
    · intro z
      dsimp only
      split
      · assumption
      · norm_num
    intro y hy
    dsimp only
    rw [ite_eq_left (hF y hy).1,mul_assoc]
    exact (hF y hy).2
  · refine ⟨fun _ => 0,fun _ => by norm_num, ?_⟩
    intro y hy
    have hlow : 1 ≤ groupTail R j * β^k := by
      rw [groupTail,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact (pow_le_pow_right₀ (by norm_num : 1 ≤ β)
        (show R-77 ≤ k by omega)).trans (le_mul_of_one_le_left (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)))
    rw [sub_zero,mul_assoc]
    exact (hb _ _ hj hy).trans (le_mul_of_one_le_right (by norm_num) hlow)

theorem access (hj : J+71 ≤ j)
    (hb : ∀ t y : ℕ, 71 ≤ t → y%3 ≠ 0 → |moment 1 t y-ρ| ≤ δ)
    (R : ℕ) :
    ∃ M : View → ℝ, (∀ v, |M v| ≤ δ) ∧ ∀ x : ℕ, x%3 ≠ 0 →
      |moment 1 j x - ρ - mean maskLaw x J (fun w => M (view R (x,w)))| ≤
        δ * γ₀ * groupTail R j := by
  choose F hF hG using cut_at_rank (j:=j-J) (by omega) hb R
  refine ⟨fun v => F v.1 v.2,fun _ => hF _ _,?_⟩
  intro x hx
  have hs : mean maskLaw x J (fun w => moment 1 (j-J) (walk x w)) =
        moment 1 j x := by
    rw [Solo.walk_step maskLaw (moment 1 (j-J))]
    unfold moment
    rw [← Function.iterate_add_apply,show J+(j-J)=j by omega]
  have he (f : List Bool → ℝ) : moment 1 j x - ρ - mean maskLaw x J f =
      mean maskLaw x J (fun w => moment 1 (j-J) (walk x w) - ρ - f w) := by
    rw [← hs]
    conv => lhs; lhs; rhs; rw [← expected_const maskFair x J ρ]
    simp only [mean,mul_sub,sum_sub_distrib]
  rw [he]
  calc
    _ ≤ mean maskLaw x J (fun w => (δ * groupTail R (j-J)) * β^rank w) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun w _ => ?_
      rcases (prob_nn maskFair x w).eq_or_lt with hz|hp
      · rw [← hz,zero_mul,zero_mul,abs_zero]
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left
        (hG (rank w) _ (walk_unit hx (prob_good maskFair _ _ hp))) hp.le
    _ ≤ (δ * groupTail R (j-J)) * (γ^J * γ₀) := by
      rw [expected_mul]
      exact mul_le_mul_of_nonneg_left (mask_rank_exact x J hx)
        (mul_nonneg (by norm_num) (groupTail_nonneg _ _))
    _ = _ := by
      unfold groupTail
      rw [show j-71=j-J-71+J by omega,pow_add]
      ring

end Gale

end Tide
#print axioms Tide.Gale.access
end CollatzLocal.TritCube.Path.Fan
end
end
