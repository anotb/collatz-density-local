module
public import FanGaleDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A previous window of observation starts at bit b of the original code.
The first inverse letter reads its final position. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
open scoped Classical
set_option maxHeartbeats 1850000

variable {A : Finset ℕ} {r : ℕ → ℕ} {b J R : ℕ}

private theorem log_den_letter (A : Finset ℕ) (r : ℕ → ℕ) (x b y t : ℕ)
    (e : Bool) (hy : y%3 ≠ 0) (he : legal y e) :
    mean maskLaw (move y e) t (fun w => Real.log (Read.den A r x b y (e::w))) =
      Real.log (1 + edgeB y e * Read.signedBias A r x (b+t)) +
      mean maskLaw (move y e) t (fun w => Real.log (Read.den A r x b (move y e) w)) := by
  let c := Real.log (1 + edgeB y e * Read.signedBias A r x (b+t))
  have split :
      mean maskLaw (move y e) t (fun w => Real.log (Read.den A r x b y (e::w))) =
      mean maskLaw (move y e) t (fun w => c + Real.log (Read.den A r x b (move y e) w)) := by
    simp only [mean]
    refine sum_congr rfl fun w hw => ?_
    rcases (prob_nn maskFair (move y e) w).eq_or_lt with hz|hp
    · rw [← hz,zero_mul,zero_mul]
    have hl := (mem_words t w).mp hw
    have hgood := prob_good maskFair _ _ hp
    simp only [Read.den,hl,Real.log_mul (Read.factor_pos A r x (b+t) hy he).ne'
      (Read.den_pos A r x b (next_unit hy he) hgood).ne',c,edgeB]
  rw [split,expected_add,expected_const maskFair]

private theorem log_den_mean (A : Finset ℕ) (r : ℕ → ℕ) (x b t y : ℕ) (hy : y%3 ≠ 0) :
    mean maskLaw y t (fun w => Real.log (Read.den A r x b y w)) =
      ∑ i ∈ range t, price (Read.signedBias A r x (b+i)) (t-1-i) y := by
  induction t generalizing y with
  | zero => simp [mean,words,Read.den]
  | succ t ih =>
    have side (e : Bool) :
        maskLaw y e * mean maskLaw (move y e) t
          (fun w => Real.log (Read.den A r x b y (e::w))) =
        maskLaw y e * (Real.log (1+edgeB y e * Read.signedBias A r x (b+t)) +
          ∑ i ∈ range t, price (Read.signedBias A r x (b+i)) (t-1-i) (move y e)) := by
      rcases (maskFair.nn y e).eq_or_lt with hz|hp
      · rw [← hz,zero_mul,zero_mul]
      have he := maskFair.action y e hp
      rw [log_den_letter A r x b y t e hy he,ih _ (next_unit hy he)]
    have shift :
        (∑ i ∈ range t, price (Read.signedBias A r x (b+i)) (t-i) y) =
        maskLaw y false * (∑ i ∈ range t, price (Read.signedBias A r x (b+i)) (t-1-i) (move y false)) +
        maskLaw y true * (∑ i ∈ range t, price (Read.signedBias A r x (b+i)) (t-1-i) (move y true)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show t-i = (t-1-i)+1 by omega,price,Function.iterate_succ_apply',Solo.step]
      rfl
    rw [mean_step,side,side,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,shift]
    simp only [price,Function.iterate_zero_apply,normScore]
    ring

theorem history_eq (A : Finset ℕ) (r : ℕ → ℕ) (b J : ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0) :
    history A r b J = total A r b (b+J) (b+J) := by
  unfold history joint total
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [charge,avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  refine congrArg (· * (A.card:ℝ)⁻¹) ?_
  refine sum_congr rfl fun x h => ?_
  rw [log_den_mean _ _ _ _ _ _ (hx x h)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show b + J - 1 - (b+i) = J-1-i by omega]

theorem ticket_pos {a : Item} (h : a.1 ∈ A) (hs : sound J a)
    (hx : ∀ x ∈ A, x%3 ≠ 0) :
    0 < ticket A r b J R a := by
  have hcard : 0 < (A.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨a.1,h⟩)
  have hw := maskFlow.product_pos (hx _ h) hs.1
  have hd := Read.den_pos A r a.1 b (hx _ h) hs.1
  have ht := Roll.turnPrior_valid.pos (lap r b R a)
  unfold ticket Read.amount
  positivity

#print axioms history_eq
#print axioms ticket_pos
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
