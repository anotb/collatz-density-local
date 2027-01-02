module
public import FanPriorLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform central interval and two geometric tails for the rank. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset
open scoped Classical
set_option maxHeartbeats 2300000

def flatRank (k₀ L k : ℕ) : ℝ :=
  (1 / (329/320:ℝ)^(Nat.dist k k₀ - L)) / (2*L + 649/9)

theorem flatRank_valid (k₀ L : ℕ) : Prior (flatRank k₀ L) := by
  constructor
  · intro k
    unfold flatRank
    positivity
  intro s
  let w : ℝ := 329/320
  let weight := fun k => 1 / w^(Nat.dist k k₀ - L)
  let central := fun k : ℕ => k₀ < k+L ∧ k ≤ k₀+L
  let A := s.filter central
  let B := s.filter fun k => ¬ central k
  let F := fun k : ℕ => k+L-k₀-1
  let shift := fun k : ℕ => if k ≤ k₀ then k+L else k-L
  have ca : A.card ≤ 2*L := by
    have sub : A.image F ⊆ range (2*L) := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      have he := (mem_filter.mp hk).2
      apply mem_range.mpr
      unfold F
      unfold central at he
      omega
    have inj : Set.InjOn F (↑A : Set ℕ) := by
      intro i hi j hj e
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      unfold central at a b
      unfold F at e
      omega
    have he := card_le_card sub
    rwa [card_image_of_injOn inj,card_range] at he
  have small : (∑ k ∈ A, weight k) ≤ (2:ℝ)*L := by
    calc
      _ ≤ ∑ _k ∈ A, (1:ℝ) := by
        refine sum_le_sum fun k _ => ?_
        unfold weight
        exact (div_le_one (by positivity)).mpr (one_le_pow₀ (show 1≤w by norm_num [w]))
      _ = A.card := by simp
      _ ≤ (2:ℝ)*L := by exact_mod_cast ca
  have inj : Set.InjOn shift (↑B : Set ℕ) := by
    intro i hi j hj e
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    unfold central at a b
    unfold shift at e
    split at e <;> split at e <;> omega
  have big : (∑ k ∈ B, weight k) ≤ (649:ℝ)/9 := by
    calc
      _ = 649/9 * ∑ k ∈ B.image shift, rankPrior w k₀ k := by
        rw [sum_image inj,mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have he := (mem_filter.mp hk).2
        unfold central at he
        have hd : Nat.dist k k₀ - L = Nat.dist (shift k) k₀ := by
          unfold Nat.dist shift
          split <;> omega
        rw [show weight k = 1/w^(Nat.dist k k₀-L) by rfl,hd,rankPrior]
        rw [← mul_div_assoc,show 649/9*((w-1)/(w+1))=1 by norm_num [w]]
      _ ≤ (649:ℝ)/9 := mul_le_of_le_one_right (by norm_num)
        ((rankPrior_valid (show 1<w by norm_num [w]) k₀).bound _)
  have h := add_le_add small big
  unfold A B at h
  rw [sum_filter_add_sum_filter_not] at h
  unfold flatRank
  rw [show (∑ k ∈ s, 1/(329/320:ℝ)^(Nat.dist k k₀-L)/(2*L+649/9)) =
    (∑ k ∈ s, weight k) / (2*L+649/9) by simp only [div_eq_mul_inv, sum_mul,weight,w]]
  exact (div_le_one (by positivity)).mpr h

private theorem linear_power (n : ℕ) : (n:ℝ) ≤ 14*(329/320:ℝ)^n := by
  have small (k : ℕ) (hk : k ≤ 36) : (k:ℝ) ≤ 14*(329/320:ℝ)^k := by
    have test : ∀ j : Fin 37, j.val * 320^j.val ≤ 14*329^j.val := by decide +kernel
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast test ⟨k, Nat.lt_succ_of_le hk⟩
  rcases le_total n 36 with hn | hn
  · exact small n hn
  induction n, hn using Nat.le_induction with
  | base => exact small _ le_rfl
  | succ n hn ih =>
    have h : (36:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,h]

theorem flatRank_mean {q : Kernel} (h : Fair q) (x t k₀ L : ℕ) (U V C : ℝ)
    (up : mean q x t (fun w => (329/320:ℝ)^rank w) ≤ U)
    (down : mean q x t (fun w => ((329/320:ℝ)⁻¹)^rank w) ≤ V)
    (cap : U / (329/320:ℝ)^k₀ + V / ((329/320:ℝ)⁻¹)^k₀ ≤ C * (329/320:ℝ)^L) :
    mean q x t (fun w => -lg (flatRank k₀ L (rank w))) ≤
      lg (2*L+649/9) + 14 * lg (329/320) * C := by
  let w : ℝ := 329/320
  let u : ℝ := 2*L + 649/9
  have hw : 0 < w := by norm_num [w]
  have hu : 0 < u := by unfold u; positivity
  have hw' : 0 ≤ lg w := div_nonneg (Real.log_nonneg (by norm_num [w]))
    (Real.log_nonneg (by norm_num))
  have point (k : ℕ) :
      -lg (flatRank k₀ L k) ≤ lg u + (14*lg w/w^L) * w^(Nat.dist k k₀) := by
    have hlin : ((Nat.dist k k₀-L:ℕ):ℝ) ≤ 14*w^(Nat.dist k k₀)/w^L := by
      rcases le_total (Nat.dist k k₀) L with hs|hs
      · rw [Nat.sub_eq_zero_of_le hs,Nat.cast_zero]; positivity
      apply (linear_power (Nat.dist k k₀ - L)).trans
      rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,Nat.sub_add_cancel hs]
    have ht : -lg (flatRank k₀ L k) = lg u + ((Nat.dist k k₀ - L:ℕ):ℝ)*lg w := by
      change -lg (1/w^(Nat.dist k k₀ - L) / u) = _
      unfold lg
      rw [Real.log_div (by positivity) hu.ne',Real.log_div (by positivity) (by positivity),
        Real.log_one,Real.log_pow]
      ring
    rw [ht]
    apply add_le_add_right
    exact (mul_le_mul_of_nonneg_right hlin hw').trans_eq (by ring)
  have hm := (mean_distance_le h x t k₀ w U V hw up down).trans cap
  calc
    _ ≤ ∑ v ∈ words t, prob q x v * (lg u+(14*lg w/w^L) * w^(Nat.dist (rank v) k₀)) :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (point _) (prob_nn h _ _)
    _ = lg u * mean q x t (fun _ => 1) +
         (14*lg w/w^L) * mean q x t (fun v => w^(Nat.dist (rank v) k₀)) := by
      rw [mean,mean,mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ lg u + (14*lg w/w^L) * (C*w^L) := by
      rw [mean_one h,mul_one]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hm (by positivity)) _
    _ = lg u + 14*lg w*C := by
      field_simp

#print axioms flatRank_valid
#print axioms flatRank_mean
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
