module
public import FanForecast
public import FanJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Entropy deficit of the next binary digit

The child probabilities are conditional frequencies of codes in A.
The entropy is in nats. The correction is a quartic function of the
conditional bias, averaged over the same input distribution.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Predict
set_option maxHeartbeats 1200000

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {i p l t : ℕ} {q : Kernel}

def bias (A : Finset ℕ) (r : ℕ → ℕ) (i p : ℕ) : ℝ :=
  theta A r i 1 p 0 - theta A r i 1 p 1

def entropyBit (u : ℝ) : ℝ :=
  ((1+u)*Real.log (1+u) + (1-u)*Real.log (1-u))/2

def bits (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) : ℝ :=
  avg A (fun x => entropyBit (bias A r i (r x%2^i)))

def creditBit (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) : ℝ :=
  avg A (fun x => 304/10000 * (bias A r i (r x%2^i))^4)

def single (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (t j : ℕ) (a : Item) : ℝ :=
  lg (dateD A r Q a.1 t a.2 j 1)

def increment (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (t j : ℕ) (a : Item) : ℝ :=
  lg (dateD A r Q a.1 t a.2 j 2) - single A r Q t j a

def weight (A : Finset ℕ) (r : ℕ → ℕ) (i p : ℕ) : ℝ :=
  (cohort A r i p).card

theorem weight_nn (A : Finset ℕ) (r : ℕ → ℕ) (i p : ℕ) : 0 ≤ weight A r i p :=
  Nat.cast_nonneg _

theorem weight_children (A : Finset ℕ) (r : ℕ → ℕ) (hp : p < 2^i) :
    weight A r (i+1) p + weight A r (i+1) (p+2^i) = weight A r i p := by
  let f := fun x => r x / 2^i % 2 = 0
  have h0 : (cohort A r i p).filter f = cohort A r (i+1) p := by
    ext x
    simp only [cohort,mem_filter,f,Nat.pow_succ,Nat.mod_mul,and_assoc]
    refine and_congr_right fun _ => ?_
    have hm := Nat.mod_lt (r x) (Nat.two_pow_pos i)
    rcases Nat.mod_two_eq_zero_or_one (r x/2^i) with hx|hx <;> simp [hx]
    omega
  have h1 : (cohort A r i p).filter (fun x => ¬f x) = cohort A r (i+1) (p+2^i) := by
    ext x
    simp only [cohort,mem_filter,f,Nat.pow_succ,Nat.mod_mul,and_assoc]
    refine and_congr_right fun _ => ?_
    have hm := Nat.mod_lt (r x) (Nat.two_pow_pos i)
    rcases Nat.mod_two_eq_zero_or_one (r x/2^i) with hx|hx <;> simp [hx]
    omega
  rw [weight,weight,weight,← Nat.cast_add,← h0,← h1,card_filter_add_card_filter_not]

theorem bias_eq (A : Finset ℕ) (r : ℕ → ℕ) (i p : ℕ) :
    bias A r i p =
      weight A r (i+1) p / weight A r i p - weight A r (i+1) (p+2^i) / weight A r i p := by
  simp [bias,theta,weight]

theorem bias_bounds (A : Finset ℕ) (r : ℕ → ℕ) (i p : ℕ) :
    -1 ≤ bias A r i p ∧ bias A r i p ≤ 1 := by
  rw [bias_eq]
  rcases (weight_nn A r i p).eq_or_lt with hz|h
  · rw [← hz,div_zero,div_zero]
    norm_num
  have hp : p < 2^i := by
    have hpos : 0 < (cohort A r i p).card := by unfold weight at h; exact_mod_cast h
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    rw [← (mem_filter.mp hx).2]
    exact Nat.mod_lt _ (Nat.two_pow_pos i)
  have h0 := weight_nn A r (i+1) p
  have h1 := weight_nn A r (i+1) (p+2^i)
  have he := weight_children A r hp
  rw [← sub_div,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith

private theorem log_mass {y : ℝ} (hy : 0 ≤ y) : y-1 ≤ y * Real.log y := by
  rcases hy.eq_or_lt with he|hp
  · rw [← he]
    norm_num
  have hx := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hy
  rwa [mul_sub,mul_one,mul_inv_cancel₀ hp.ne'] at hx

theorem entropyBit_nonneg {u : ℝ} (hu : -1 ≤ u ∧ u ≤ 1) : 0 ≤ entropyBit u := by
  apply div_nonneg _ (by norm_num : (0:ℝ) ≤ 2)
  have h0 := log_mass (show 0 ≤ 1+u by linarith)
  have h1 := log_mass (show 0 ≤ 1-u by linarith)
  linarith only [h0,h1]

theorem bits_nonneg (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) : 0 ≤ bits A r i :=
  div_nonneg (sum_nonneg fun _ _ => entropyBit_nonneg (bias_bounds _ _ _ _)) (Nat.cast_nonneg _)

theorem creditBit_nonneg (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) : 0 ≤ creditBit A r i := by
  rw [creditBit,avg]
  exact div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)

theorem creditBit_le (hA : A.Nonempty) (r : ℕ → ℕ) (i : ℕ) : creditBit A r i ≤ 0.0304 := by
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  rw [creditBit,avg,div_le_iff₀ hc,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  have hh : |bias A r i (r x%2^i)| ≤ 1 := abs_le.mpr (bias_bounds _ _ _ _)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hh 4
  rw [Even.pow_abs (by decide : Even 4),one_pow] at h4
  linarith only [h4]

#print axioms bias_bounds
#print axioms bits_nonneg
#print axioms creditBit_le
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
