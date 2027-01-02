module
public import FanRollBudget
public import FanInfo
import all FanKL
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Information lower bound for the separate rank and turn priors. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Roll
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {A B : Finset ℕ} {l t m : ℕ} {q : Kernel} {F : Item → ℝ} {G H : ℕ → ℝ}

theorem ref_pos (hq : Fair q) (hG : Prior G) (hH : Prior H) (hf : Decoder l t A F)
    {a : Item} (ha : a ∈ live l t A q) :
    0 < refMass l t m G H F a := by
  obtain ⟨hx,hs⟩ := live_good hq ha
  have hg := hG.pos (rank a.2)
  have hh := hH.pos (turns l t a)
  have hd := hf.pos a hx hs
  unfold refMass
  positivity

def info (l t m : ℕ) (A : Finset ℕ) (q : Kernel) (G H : ℕ → ℝ) (F : Item → ℝ)
    (a : Item) := lg (QMass A q a / refMass l t m G H F a)

theorem lower (hq : Fair q) (hA : A.Nonempty)
    (hG : Prior G) (hH : Prior H) (hf : Decoder l t A F)
    (d : ℕ) (hB : 3/2 * (B.card:ℝ) / 3^m * 2^d ≤ 1)
    {ε : ℝ} (hm : joint q A t (miss m B) ≤ ε) :
    d - ((d:ℝ)+7)*ε - 3/(256*Real.log 2) ≤
      joint q A t (info l t m A q G H F) := by
  let P := QMass A q
  let R := refMass l t m G H F
  let S := live l t A q
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : ∀ a ∈ S, a.1 ∈ A ∧ sound t a := fun _ ha => live_good hq ha
  have hR : (∑ a ∈ S, R a) ≤ 3/2 := ref_total hG hH hf hg
  have hP : ∑ a ∈ S, P a = 1 := live_one hq hA l t
  have hF : (∑ a ∈ S, if fit m B a then R a else 0)*2^d ≤ 1 := by
    rw [← sum_filter]
    exact (mul_le_mul_of_nonneg_right (ref_hit hG hH hf B hg) (by positivity)).trans hB
  have hu (a : Item) (ha : a ∈ S) :
      P a * (d:ℝ) - (P a * miss m B a) * (d+7) + P a * (Real.log 2)⁻¹ ≤
        P a * info l t m A q G H F a +
          ((if fit m B a then R a else 0)*2^d + R a*(1/128)) * (Real.log 2)⁻¹ := by
    have hp : 0 < P a := live_mass ha
    have hr : 0 < R a := ref_pos hq hG hH hf ha
    change _ ≤ P a * lg (P a / R a) + _
    by_cases h : fit m B a
    · have ht := Fan.test_lt hp hr (show 0 < (2:ℝ)^d by positivity)
      rw [lg_pow,lg_two,div_eq_mul_inv,div_eq_mul_inv (R a * _)] at ht
      rw [miss,ite_eq_left h,ite_eq_left h]
      linarith only [ht,show 0 ≤ R a * (Real.log 2)⁻¹ by positivity]
    · have ht := Fan.test_lt hp hr (show 0 < (1/128:ℝ) by positivity)
      have hlo : lg (1/128) = -7 := by
        have hi := lg_pow 2 7
        rw [lg_two] at hi
        rw [show (1/128:ℝ) = ((2:ℝ)^7)⁻¹ by norm_num,lg,Real.log_inv,neg_div]
        change -lg ((2:ℝ)^7) = _
        rw [hi]
        norm_num
      rw [hlo,div_eq_mul_inv (P a),div_eq_mul_inv (R a * _)] at ht
      rw [miss,ite_eq_right h,ite_eq_right h]
      linarith only [ht]
  have hsum := sum_le_sum hu
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,hP,
    sum_add_distrib,← sum_mul,sum_add_distrib,← sum_mul,← sum_mul] at hsum
  rw [joint_live hq l] at hm ⊢
  have hc := mul_le_mul_of_nonneg_right hm (show 0 ≤ (d:ℝ)+7 by positivity)
  have hR' := mul_le_mul_of_nonneg_right hR (inv_nonneg.mpr hL.le)
  have hF' := mul_le_mul_of_nonneg_right hF (inv_nonneg.mpr hL.le)
  rw [div_eq_mul_inv, mul_inv_rev]
  dsimp only [S,P,R] at *
  linarith only [hsum,hc,hR',hF']

#print axioms lower
end CollatzLocal.TritCube.Path.Fan.Roll
end
end
