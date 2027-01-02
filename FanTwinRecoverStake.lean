module
public import FanTwinRecoverDefs
import all FanGaleStake
import FanExpectation
import FanGroup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A fixed observation gives a digit-by-digit bet with mean capital at most one.
An absent child contributes zero to the conditional expectation. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Forecast
set_option maxHeartbeats 1500000

variable {lo hi b : ℕ}

private def gain (z L m : ℝ) (d : Bool) : ℝ :=
  Look.sg d*m/L - Real.log (Real.cosh (m/L)) - Real.log (1 + Look.sg d*z)

private def prior (A : Finset ℕ) (r : ℕ → ℕ) (lo hi : ℕ)
    (L : ℝ) (M : ℕ → ℕ → Gale.View → ℝ) (v : Gale.View) (c : ℕ) : ℝ :=
  ∑ i ∈ Ico lo hi, gain (bias A r i (c%2^i)) L (M i (c%2^i) v) (digit c i)

private theorem prior_mod (L : ℝ) (M : ℕ → ℕ → Gale.View → ℝ) (A : Finset ℕ) (r : ℕ → ℕ)
    (c : ℕ) (v : Gale.View) (hh : hi ≤ b) :
    prior A r lo hi L M v (c%2^b) = prior A r lo hi L M v c := by
  refine sum_congr rfl fun i h => ?_
  have hi' := (mem_Ico.mp h).2.trans_le hh
  have hd (n : ℕ) : digit (n%2^(i+1)) i = digit n i := by
    simp only [digit, pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [← hd (c%2^b), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi'), hd,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi'.le)]

theorem earned_const (L : ℝ) (M : ℕ → ℕ → Gale.View → ℝ) (A : Finset ℕ) (r : ℕ → ℕ)
    {x y : ℕ} (v : Gale.View) (hh : hi ≤ b) (h : r x%2^b = r y%2^b) :
    earned A r lo hi L M x v = earned A r lo hi L M y v := by
  change prior A r lo hi L M v (r x) = prior A r lo hi L M v (r y)
  rw [← prior_mod L M A r (r x) v hh, h, prior_mod L M A r (r y) v hh]

private theorem mean_gain (z L m : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) :
    Look.expBit z (fun d => Real.exp (gain z L m d)) ≤ 1 := by
  let t := m/L
  have h0 := Gale.branch (show 0 ≤ 1+z by linarith only [hz.1]) t t
  have h1 := Gale.branch (show 0 ≤ 1-z by linarith only [hz.2]) (-t) t
  simp only [Look.expBit,Look.probBit,gain,Look.sg,Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_mul,neg_div,← sub_eq_add_neg]
  refine (add_le_add h0 h1).trans ?_
  rw [← add_div,div_le_iff₀ (mul_pos (by norm_num) (Real.cosh_pos t)),Real.cosh_eq]
  exact le_of_eq (by ring)

private theorem one_step (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ)
    (L : ℝ) (m g : ℕ → ℝ) :
    avg A (fun x => Real.exp (bet A r i L (m (r x%2^i)) x) * Real.exp (g (r x%2^i))) ≤
    avg A (fun x => Real.exp (g (r x%2^i))) := by
  let f (p : ℕ) (d : Bool) := Real.exp (gain (bias A r i p) L (m p) d) * Real.exp (g p)
  refine (Look.avg_digit A r i f).le.trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun x _ => ?_
  have h := mul_le_mul_of_nonneg_right
    (mean_gain _ L (m (r x%2^i)) (bias_bounds A r i (r x%2^i))) (Real.exp_pos (g (r x%2^i))).le
  simpa only [f,Look.expBit,one_mul,add_mul,mul_assoc] using h

private theorem earned_step (L : ℝ) (M : ℕ → ℕ → Gale.View → ℝ) (A : Finset ℕ) (r : ℕ → ℕ)
    (v : Gale.View) (h : lo ≤ hi) :
    avg A (fun x => Real.exp (earned A r lo (hi+1) L M x v)) ≤
    avg A (fun x => Real.exp (earned A r lo hi L M x v)) := by
  have hc : Ico lo (hi+1) = insert hi (Ico lo hi) := by
    ext i
    simp only [mem_Ico,mem_insert]
    omega
  have he (x : ℕ) : earned A r lo (hi+1) L M x v =
      bet A r hi L (M hi (r x%2^hi) v) x + earned A r lo hi L M x v := by
    rw [earned,hc,sum_insert (by simp)]
    rfl
  have hb := one_step A r hi L (fun p => M hi p v) (prior A r lo hi L M v)
  simp only [prior_mod L M A r _ v (le_refl hi)] at hb
  simp only [he,Real.exp_add]
  exact hb

theorem earned_bound (L : ℝ) (M : ℕ → ℕ → Gale.View → ℝ) (A : Finset ℕ) (r : ℕ → ℕ)
    (lo hi : ℕ) (v : Gale.View) :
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

theorem wager_sum {A : Finset ℕ} (r : ℕ → ℕ) (lo hi J R : ℕ) (L : ℝ)
    (M : ℕ → ℕ → Gale.View → ℝ) :
    (∑ i ∈ Ico lo hi, joint maskLaw A J (fun a => stake r i L (M i (r a.1%2^i) (Gale.view R a)) a.1)) =
      joint maskLaw A J (fun a => earned A r lo hi L M a.1 (Gale.view R a)) +
        ∑ i ∈ Ico lo hi, bits A r i := by
  have hbits (i : ℕ) :
      joint maskLaw A J (fun a => Real.log (1 + Read.signedBias A r a.1 i)) = bits A r i := by
    simp only [joint,expected_const maskFair,Gale.wager_avg]
  have hsum (f : ℕ → Item → ℝ) :
      joint maskLaw A J (fun a => ∑ i ∈ Ico lo hi, f i a) =
        ∑ i ∈ Ico lo hi, joint maskLaw A J (f i) := by
    simp only [joint_live maskFair 0,mul_sum]
    rw [sum_comm]
  rw [← sub_eq_iff_eq_add,← sum_sub_distrib]
  unfold earned
  rw [hsum (fun i a => bet A r i L (M i (r a.1%2^i) (Gale.view R a)) a.1)]
  refine sum_congr rfl fun i _ => ?_
  rw [← hbits i]
  simp only [joint_live maskFair 0,bet,mul_sub,sum_sub_distrib]

#print axioms earned_const
#print axioms earned_bound
#print axioms wager_sum
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
