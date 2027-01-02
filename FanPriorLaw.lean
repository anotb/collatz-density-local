module
public import FanCode
public import FanMomentBound
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-sided geometric prior, restricted to nonnegative ranks.
The finite log bound uses the tangent to the logarithm at the supplied
moment cap. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def rankPrior (w : ℝ) (k₀ k : ℕ) : ℝ :=
  (w-1)/(w+1) / w^(Nat.dist k k₀)

private theorem tail_bound {z : ℝ} (hz : 0 < z) (hz' : z < 1) (s : Finset ℕ) :
    (∑ i ∈ s, z^i) ≤ 1/(1-z) := by
  have part (n : ℕ) : (∑ i ∈ range n, z^i) * (1-z) = 1-z^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring
  have sub : s ⊆ range (s.sup id + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  rw [le_div_iff₀ (sub_pos.mpr hz'),part]
  exact sub_le_self _ (by positivity)

private theorem two_sides {z : ℝ} (hz : 0 < z) (hz' : z < 1) (k₀ : ℕ) (s : Finset ℕ) :
    (∑ k ∈ s, z^(Nat.dist k k₀)) ≤ z * (1/(1-z)) + 1/(1-z) := by
  let L := s.filter (fun k => k < k₀)
  let R := s.filter (fun k => ¬ k < k₀)
  have left : (∑ k ∈ L, z^(Nat.dist k k₀)) ≤ z * (1/(1-z)) := by
    let f := fun k => k₀-k-1
    have inj : Set.InjOn f (↑L : Set ℕ) := by
      intro i hi j hj he
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      unfold f at he
      omega
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (tail_bound hz hz' (L.image f)) hz.le)
    rw [sum_image inj,mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have h := (mem_filter.mp hi).2
    rw [show Nat.dist i k₀ = f i+1 by unfold Nat.dist f; omega,pow_succ']
  have right : (∑ k ∈ R, z^(Nat.dist k k₀)) ≤ 1/(1-z) := by
    let f := fun k => Nat.dist k k₀
    have inj : Set.InjOn f (↑R : Set ℕ) := by
      intro i hi j hj he
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      unfold f Nat.dist at he
      omega
    refine le_trans (le_of_eq ?_) (tail_bound hz hz' (R.image f))
    rw [sum_image inj]
  have h := add_le_add left right
  unfold L R at h
  rwa [sum_filter_add_sum_filter_not] at h

theorem rankPrior_valid {w : ℝ} (hw : 1 < w) (k₀ : ℕ) : Prior (rankPrior w k₀) := by
  have hw₀ := zero_lt_one.trans hw
  have hw₁ := sub_pos.mpr hw
  constructor
  · intro k
    unfold rankPrior
    positivity
  intro s
  have hz : w⁻¹ < 1 := (inv_lt_one₀ hw₀).mpr hw
  have h := two_sides (inv_pos.mpr hw₀) hz k₀ s
  calc
    _ = (w-1)/(w+1) * ∑ k ∈ s, (w⁻¹)^(Nat.dist k k₀) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [inv_pow,← div_eq_mul_inv,rankPrior]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (show 0 ≤ (w-1)/(w+1) by positivity)
    _ = 1 := by
      have h₁ : 0 < 1-w⁻¹ := sub_pos.mpr hz
      field_simp
      ring

private theorem sum_divisor {α : Type} (s : Finset α) (f : α → ℝ) (v : ℝ) :
    (∑ a ∈ s, f a) / v = ∑ a ∈ s, f a / v := by
  simp only [div_eq_mul_inv,sum_mul]

/-- Jensen's bound with a known upper bound for the first moment. -/
theorem mean_lg_cap {q : Kernel} (h : Fair q) (x t : ℕ) (F : List Bool → ℝ)
    (hF : ∀ u ∈ words t, 0 < F u) (U : ℝ) (hu : 0 < U)
    (hb : mean q x t F ≤ U) :
    mean q x t (fun u => lg (F u)) ≤ lg U := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a : mean q x t (fun u => Real.log (F u)) ≤ Real.log U := by
    calc
      _ ≤ ∑ u ∈ words t, prob q x u * (F u / U + (Real.log U - 1)) := by
        refine sum_le_sum ?_
        intro u hm
        apply mul_le_mul_of_nonneg_left _ (prob_nn h x u)
        have ht := Real.log_le_sub_one_of_pos (div_pos (hF u hm) hu)
        rw [Real.log_div (hF u hm).ne' hu.ne'] at ht
        linarith only [ht]
      _ = mean q x t F / U + (Real.log U - 1) * mean q x t (fun _ => 1) := by
        rw [mean,mean,sum_divisor,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun _ _ => ?_
        ring
      _ ≤ Real.log U := by
        rw [mean_one h,mul_one]
        linarith only [(div_le_one hu).mpr hb]
  simpa only [mean,lg,← mul_div_assoc,← sum_divisor] using div_le_div_of_nonneg_right a hp.le

private theorem distance_split {w : ℝ} (hw : 0 < w) (k k₀ : ℕ) :
    w^(Nat.dist k k₀) ≤ w^k / w^k₀ + (w⁻¹)^k / (w⁻¹)^k₀ := by
  rcases le_total k₀ k with hk|hk
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [Nat.dist_eq_sub_of_le_right hk, le_div_iff₀ (by positivity),
        ← pow_add,Nat.sub_add_cancel hk]
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [Nat.dist_eq_sub_of_le hk,inv_pow,inv_pow,inv_div_inv,
        le_div_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel hk]

theorem mean_distance_le {q : Kernel} (h : Fair q) (x t k₀ : ℕ)
    (w U V : ℝ) (hw : 0 < w)
    (up : mean q x t (fun u => w^(rank u)) ≤ U)
    (down : mean q x t (fun u => (w⁻¹)^(rank u)) ≤ V) :
    mean q x t (fun u => w^(Nat.dist (rank u) k₀)) ≤ U / w^k₀ + V / (w⁻¹)^k₀ := by
  refine le_trans ?_ (add_le_add
    (div_le_div_of_nonneg_right up (by positivity))
    (div_le_div_of_nonneg_right down (by positivity)))
  rw [mean,mean,mean,sum_divisor,sum_divisor,← sum_add_distrib]
  refine sum_le_sum ?_
  intro u _
  rw [mul_div_assoc,mul_div_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (distance_split hw (rank u) k₀) (prob_nn h x u)

/-- The two moment bounds are independent and may use different potentials. -/
theorem mean_prior_le {q : Kernel} (h : Fair q) (x t k₀ : ℕ)
    (w U V C : ℝ) (hw : 1 < w)
    (up : mean q x t (fun u => w^(rank u)) ≤ U)
    (down : mean q x t (fun u => (w⁻¹)^(rank u)) ≤ V)
    (cap : U / w^k₀ + V / (w⁻¹)^k₀ ≤ C) :
    mean q x t (fun u => -lg (rankPrior w k₀ (rank u))) ≤ lg ((w+1)/(w-1) * C) := by
  have hw₀ := zero_lt_one.trans hw
  have hw₁ := sub_pos.mpr hw
  have hb := (mean_distance_le h x t k₀ w U V hw₀ up down).trans cap
  have hC : 0 < C := by
    refine lt_of_lt_of_le zero_lt_one (le_trans ?_ hb)
    rw [← mean_one h x t]
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (one_le_pow₀ hw.le) (prob_nn h x u)
  let F (u : List Bool) := (rankPrior w k₀ (rank u))⁻¹
  have hF (u : List Bool) : F u = (w+1)/(w-1) * w^(Nat.dist (rank u) k₀) := by
    unfold F rankPrior
    field_simp
  have hu : mean q x t F ≤ (w+1)/(w-1) * C := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [mean,mean,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [hF,mul_left_comm]
  have hpos (u : List Bool) (_ : u ∈ words t) : 0 < F u :=
    inv_pos.mpr ((rankPrior_valid hw k₀).pos (rank u))
  simpa only [F,lg,Real.log_inv,neg_div] using mean_lg_cap h x t F hpos _ (by positivity) hu

#print axioms rankPrior_valid
#print axioms mean_lg_cap
#print axioms mean_distance_le
#print axioms mean_prior_le
end CollatzLocal.TritCube.Path.Fan
end
end
