module
public import FanTideWindow
public import FanTideRankJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset Forecast
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {A : Finset ℕ} {l t J K R i : ℕ} {h L fee prob C : ℝ}

private theorem clear_prob (A B U V q : ℝ) (hb : 0 < B) (hv : 0 < V)
    (he : A*1159748718*10000*V ≤ q*U*B*1000000000) :
    A/B*(1159748718/1000000000) ≤ q/10000 * (U/V) := by
  field_simp
  linarith only [he]

theorem prob_of_nat (K R q : ℕ) (test : 1009290063^(K-71)*1159748718*10000*320^(R-77) ≤
    q*329^(R-77)*1000000000^(K-71)*1000000000) :
    (1009290063/1000000000:ℝ)^(K-71)*(1159748718/1000000000) ≤
      (q:ℝ)/10000*(329/320:ℝ)^(R-77) := by
  rw [div_pow,div_pow]
  refine clear_prob _ _ _ _ _ (by positivity) (by positivity) ?_
  exact_mod_cast test

def groupTail (R j : ℕ) : ℝ :=
  (1009290063/1000000000:ℝ)^(j-71)*(1159748718/1000000000) / (329/320:ℝ)^(R-77)

theorem groupTail_nonneg (R j : ℕ) : 0 ≤ groupTail R j := by
  unfold groupTail
  positivity

theorem groupTail_rank (R j x : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x (j-71) (fun w => (329/320:ℝ)^rank w) ≤
      groupTail R j * (329/320:ℝ)^(R-77) := by
  rw [groupTail,div_mul_cancel₀ _ (by positivity)]
  exact mask_rank_exact x _ hx

private theorem one_tail (R j : ℕ) (hj : 72 ≤ j) :
    groupTail R j ≤ 109 * (groupTail R j - groupTail R (j-1)) := by
  have he : groupTail R j = 1009290063/1000000000 * groupTail R (j-1) := by
    unfold groupTail
    rw [show j-71 = j-1-71+1 by omega,pow_succ]
    ring
  rw [he]
  linarith only [groupTail_nonneg R (j-1)]

theorem groupTail_sum (hj : 73 ≤ J) (hjk : J ≤ K) (hk : K ≤ t)
    (hp : (1009290063/1000000000:ℝ)^(K-71)*(1159748718/1000000000) ≤
      prob*(329/320:ℝ)^(R-77)) :
    (∑ i ∈ Ico (t-K) (t+1-J), groupTail R (t-1-i)) ≤ 109 * prob := by
  let F := fun i => groupTail R (t-1-i)
  have step i (hi : i ∈ Ico (t-K) (t+1-J)) : F i ≤ 109 * (F i - F (i+1)) := by
    obtain ⟨_,hib⟩ := mem_Ico.mp hi
    unfold F
    rw [show t-1-(i+1) = t-1-i-1 by omega]
    exact one_tail R _ (by omega)
  have ft (n : ℕ) : (∑ i ∈ range n, (F i - F (i+1))) = F 0 - F n := by
    rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_range_sub,neg_sub]
  have ft' := ft (t+1-J)
  rw [← sum_range_add_sum_Ico (fun i => F i - F (i+1)) (by omega : t-K ≤ t+1-J),ft] at ft'
  have hf : F (t-K) ≤ prob := by
    unfold F groupTail
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1009290063/1000000000)
        (show t-1-(t-K)-71 ≤ K-71 by omega)) (by positivity : (0:ℝ) ≤ 1159748718/1000000000)).trans hp
  have he : 0 ≤ F (t+1-J) := groupTail_nonneg _ _
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  linarith only [ft',hf,he]

theorem group_gap (hA : A.Nonempty)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (ht : 3^l ≤ 2^t) (hj : 73 ≤ J) (hjk : J ≤ K) (hk : K ≤ t)
    (hrl : R ≤ l) (hw : 128*3^R ≤ 2^(J-1)) :
    (∑ i ∈ Ico (t-K) (t+1-J), observedBits A (code l t) R i) ≤
      (∑ i ∈ Ico (t-K) t, bits A (code l t) i) + 1/128 := by
  refine (window_code (a:=t-K) (b:=t+1-J) hA inj ht hrl (by omega) (by omega)).trans ?_
  refine add_le_add le_rfl ?_
  rw [show t-(t+1-J) = J-1 by omega]
  have hs : (3:ℝ)^R / 2^(J-1) ≤ 1/128 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hw
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  linarith only [hs]

#print axioms prob_of_nat
#print axioms groupTail_rank
#print axioms groupTail_sum
#print axioms group_gap
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
