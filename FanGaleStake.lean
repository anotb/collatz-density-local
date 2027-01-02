module
public import FanGaleDefs
import FanGroup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A fixed observation gives a digit-by-digit bet with mean capital at most one.
An absent child contributes zero to the conditional expectation. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
set_option maxHeartbeats 1500000

variable {lo hi b : ℕ}

private def gain (z L m : ℝ) (d : Bool) : ℝ :=
  Look.sg d*z*m/L - Real.log (Real.cosh (z*m/L)) - Real.log (1 + Look.sg d*z)

private def prior (A : Finset ℕ) (r : ℕ → ℕ) (lo hi : ℕ)
    (L : ℝ) (M : ℕ → View → ℝ) (v : View) (c : ℕ) : ℝ :=
  ∑ i ∈ Ico lo hi, gain (bias A r i (c%2^i)) L (M i v) (digit c i)

private theorem prior_mod (L : ℝ) (M : ℕ → View → ℝ) (A : Finset ℕ) (r : ℕ → ℕ)
    (c : ℕ) (v : View) (hh : hi ≤ b) :
    prior A r lo hi L M v (c%2^b) = prior A r lo hi L M v c := by
  refine sum_congr rfl fun i h => ?_
  have hi' := (mem_Ico.mp h).2.trans_le hh
  have hd (n : ℕ) : digit (n%2^(i+1)) i = digit n i := by
    simp only [digit, pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [← hd (c%2^b), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi'), hd,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi'.le)]

theorem earned_const (L : ℝ) (M : ℕ → View → ℝ) (A : Finset ℕ) (r : ℕ → ℕ)
    {x y : ℕ} (v : View) (hh : hi ≤ b) (h : r x%2^b = r y%2^b) :
    earned A r lo hi L M x v = earned A r lo hi L M y v := by
  change prior A r lo hi L M v (r x) = prior A r lo hi L M v (r y)
  rw [← prior_mod L M A r (r x) v hh, h, prior_mod L M A r (r y) v hh]

theorem wager_avg (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) :
    avg A (fun x => Real.log (1 + Read.signedBias A r x i)) = bits A r i := by
  let f (p : ℕ) (d : Bool) := Real.log (1 + Look.sg d * bias A r i p)
  refine (Look.avg_digit A r i f).trans ?_
  apply congrArg (avg A)
  funext x
  simp only [f,entropyBit,Look.expBit,Look.probBit,Look.sg,Bool.false_eq_true,ite_false,
    ite_true,neg_one_mul,one_mul,← sub_eq_add_neg]
  ring

private theorem branch {s : ℝ} (hs : 0 ≤ s) (u v : ℝ) :
    s/2 * Real.exp (u - Real.log (Real.cosh v) - Real.log s) ≤
      Real.exp u / (2 * Real.cosh v) := by
  have hc := Real.cosh_pos v
  rcases hs.eq_or_lt with h|h
  · rw [← h,zero_div,zero_mul]
    exact div_nonneg (Real.exp_pos _).le (by positivity)
  rw [Real.exp_sub,Real.exp_sub,Real.exp_log h,Real.exp_log hc]
  exact le_of_eq (by field_simp)

private theorem mean_gain (z L m : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) :
    Look.expBit z (fun d => Real.exp (gain z L m d)) ≤ 1 := by
  let t := z*m/L
  have h0 := branch (show 0 ≤ 1+z by linarith only [hz.1]) t t
  have h1 := branch (show 0 ≤ 1-z by linarith only [hz.2]) (-t) t
  simp only [Look.expBit,Look.probBit,gain,Look.sg,Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_mul,neg_div,← sub_eq_add_neg]
  refine (add_le_add h0 h1).trans ?_
  rw [← add_div,div_le_iff₀ (mul_pos (by norm_num) (Real.cosh_pos t)),Real.cosh_eq]
  exact le_of_eq (by ring)

private theorem one_step (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ)
    (L m : ℝ) (g : ℕ → ℝ) :
    avg A (fun x => Real.exp (wager A r i L m x) * Real.exp (g (r x%2^i))) ≤
    avg A (fun x => Real.exp (g (r x%2^i))) := by
  let f (p : ℕ) (d : Bool) := Real.exp (gain (bias A r i p) L m d) * Real.exp (g p)
  refine (Look.avg_digit A r i f).le.trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun x _ => ?_
  have h := mul_le_mul_of_nonneg_right
    (mean_gain _ L m (bias_bounds A r i (r x%2^i))) (Real.exp_pos (g (r x%2^i))).le
  simpa only [f,Look.expBit,one_mul,add_mul,mul_assoc] using h

private theorem earned_step (L : ℝ) (M : ℕ → View → ℝ) (A : Finset ℕ) (r : ℕ → ℕ)
    (v : View) (h : lo ≤ hi) :
    avg A (fun x => Real.exp (earned A r lo (hi+1) L M x v)) ≤
    avg A (fun x => Real.exp (earned A r lo hi L M x v)) := by
  have hc : Ico lo (hi+1) = insert hi (Ico lo hi) := by
    ext i
    simp only [mem_Ico,mem_insert]
    omega
  have he (x : ℕ) : earned A r lo (hi+1) L M x v =
      wager A r hi L (M hi v) x + earned A r lo hi L M x v := by
    rw [earned,hc,sum_insert (by simp)]
    rfl
  have hb := one_step A r hi L (M hi v) (prior A r lo hi L M v)
  simp only [prior_mod L M A r _ v (le_refl hi)] at hb
  simp only [he,Real.exp_add]
  exact hb

theorem earned_bound (L : ℝ) (M : ℕ → View → ℝ) (A : Finset ℕ) (r : ℕ → ℕ)
    (lo hi : ℕ) (v : View) :
    (∑ x ∈ A, Real.exp (earned A r lo hi L M x v)) ≤ A.card := by
  rcases A.eq_empty_or_nonempty with ha | ha
  · simp [ha]
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  induction hi with
  | zero => simp [earned]
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · have hs := earned_step L M A r v h
      unfold avg at hs
      exact ((div_le_div_iff_of_pos_right hc).mp hs).trans ih
    · simp [earned,Ico_eq_empty_of_le (show hi+1 ≤ lo by omega)]

#print axioms earned_const
#print axioms wager_avg
#print axioms earned_bound
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
