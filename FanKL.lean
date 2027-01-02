module
public import FanJoint
public import FanBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Entropy lower bound for any positive collection of conditional decoders. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

private theorem test_lt {p r y : ℝ} (hp : 0 < p) (hr : 0 < r) (hy : 0 < y) :
    (p * lg y + p / Real.log 2) ≤ p * lg (p/r) + (r*y) / Real.log 2 := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < r*y/p by positivity)) hp.le
  rw [Real.log_div (by positivity) hp.ne', Real.log_mul hr.ne' hy.ne',
    mul_sub p, mul_sub p, mul_div_cancel₀ _ hp.ne'] at h
  unfold lg
  rw [Real.log_div hp.ne' hr.ne',← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith only [h]

variable {A B : Finset ℕ} {l t m : ℕ} {q : Kernel} {F : Item → ℝ} {G : ℕ → ℝ}

theorem ref_pos (hq : Fair q) (hG : Prior G) (hf : Decoder l t A F)
    {a : Item} (ha : a ∈ live l t A q) :
    0 < refMass l t m G F a := by
  obtain ⟨hx,hs⟩ := live_good hq ha
  have hg := hG.pos (rank a.2)
  have hd := hf.pos a hx hs
  unfold refMass
  positivity

def miss (m : ℕ) (B : Finset ℕ) (a : Item) : ℝ := if fit m B a then 0 else 1

def info (l t m : ℕ) (A : Finset ℕ) (q : Kernel) (G : ℕ → ℝ) (F : Item → ℝ)
    (a : Item) := lg (QMass A q a / refMass l t m G F a)

theorem lower (hq : Fair q) (hA : A.Nonempty)
    (hG : Prior G) (hf : Decoder l t A F)
    (d : ℕ) (hB : 3/2 * (B.card:ℝ) / 3^m * 2^d ≤ 1)
    {ε : ℝ} (hm : joint q A t (miss m B) ≤ ε) :
    d - ((d:ℝ)+7)*ε - 3/(256*Real.log 2) ≤
      joint q A t (info l t m A q G F) := by
  let P := QMass A q
  let R := refMass l t m G F
  let S := live l t A q
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : ∀ a ∈ S, a.1 ∈ A ∧ sound t a := fun _ ha => live_good hq ha
  have hR : (∑ a ∈ S, R a) ≤ 3/2 := ref_total hG hf hg
  have hP : ∑ a ∈ S, P a = 1 := live_one hq hA l t
  have hF : (∑ a ∈ S, if fit m B a then R a else 0)*2^d ≤ 1 := by
    rw [← sum_filter]
    exact (mul_le_mul_of_nonneg_right (ref_hit hG hf B hg) (by positivity)).trans hB
  have hu (a : Item) (ha : a ∈ S) :
      P a * (d:ℝ) - (P a * miss m B a) * (d+7) + P a * (Real.log 2)⁻¹ ≤
        P a * info l t m A q G F a +
          ((if fit m B a then R a else 0)*2^d + R a*(1/128)) * (Real.log 2)⁻¹ := by
    have hp : 0 < P a := live_mass ha
    have hr : 0 < R a := ref_pos hq hG hf ha
    change _ ≤ P a * lg (P a / R a) + _
    by_cases h : fit m B a
    · have ht := test_lt hp hr (show 0 < (2:ℝ)^d by positivity)
      rw [lg_pow,lg_two,div_eq_mul_inv,div_eq_mul_inv (R a * _)] at ht
      rw [miss,ite_eq_left h,ite_eq_left h]
      linarith only [ht,show 0 ≤ R a * (Real.log 2)⁻¹ by positivity]
    · have ht := test_lt hp hr (show 0 < (1/128:ℝ) by positivity)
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
end CollatzLocal.TritCube.Path.Fan
end
end
