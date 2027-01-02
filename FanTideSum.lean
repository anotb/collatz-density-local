module
public import FanTideDefs
public import FanTideReadPrice
public import FanRoll
import Mathlib.Tactic.Ring

/-! The first inverse edge reads the last bit. Summing over the previous
edges gives the iterated expected logarithm used in the charge. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

private theorem log_den_letter (A : Finset ℕ) (r : ℕ → ℕ) (x y t : ℕ)
    (e : Bool) (hy : y%3 ≠ 0) (he : legal y e) :
    mean maskLaw (move y e) t (fun w => Real.log (Read.den A r x 0 y (e::w))) =
      Real.log (1 + edgeB y e * Read.signedBias A r x t) +
      mean maskLaw (move y e) t (fun w => Real.log (Read.den A r x 0 (move y e) w)) := by
  let c := Real.log (1 + edgeB y e * Read.signedBias A r x t)
  have split :
      mean maskLaw (move y e) t (fun w => Real.log (Read.den A r x 0 y (e::w))) =
      mean maskLaw (move y e) t (fun w => c + Real.log (Read.den A r x 0 (move y e) w)) := by
    simp only [mean]
    refine sum_congr rfl fun w hw => ?_
    rcases (prob_nn maskFair (move y e) w).eq_or_lt with hz|hp
    · rw [← hz,zero_mul,zero_mul]
    have hl := (mem_words t w).mp hw
    have hgood := prob_good maskFair _ _ hp
    simp only [Read.den,hl,Nat.zero_add,Real.log_mul (Read.factor_pos A r x t hy he).ne'
      (Read.den_pos A r x 0 (next_unit hy he) hgood).ne',c,edgeB]
  rw [split,expected_add,expected_const maskFair]

private theorem log_den_mean (A : Finset ℕ) (r : ℕ → ℕ) (x t y : ℕ) (hy : y%3 ≠ 0) :
    mean maskLaw y t (fun w => Real.log (Read.den A r x 0 y w)) =
      ∑ i ∈ range t, price (Read.signedBias A r x i) (t-1-i) y := by
  induction t generalizing y with
  | zero => simp [mean,words,Read.den]
  | succ t ih =>
    have side (e : Bool) :
        maskLaw y e * mean maskLaw (move y e) t
          (fun w => Real.log (Read.den A r x 0 y (e::w))) =
        maskLaw y e * (Real.log (1+edgeB y e * Read.signedBias A r x t) +
          ∑ i ∈ range t, price (Read.signedBias A r x i) (t-1-i) (move y e)) := by
      rcases (maskFair.nn y e).eq_or_lt with hz|hp
      · rw [← hz,zero_mul,zero_mul]
      have he := maskFair.action y e hp
      rw [log_den_letter A r x y t e hy he,ih _ (next_unit hy he)]
    have shift :
        (∑ i ∈ range t, price (Read.signedBias A r x i) (t-i) y) =
        maskLaw y false * (∑ i ∈ range t, price (Read.signedBias A r x i) (t-1-i) (move y false)) +
        maskLaw y true * (∑ i ∈ range t, price (Read.signedBias A r x i) (t-1-i) (move y true)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show t-i = (t-1-i)+1 by omega,price,Function.iterate_succ_apply',Solo.step]
      rfl
    rw [mean_step,side,side,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,shift]
    simp only [price,Function.iterate_zero_apply,normScore]
    ring

theorem charge_eq (A : Finset ℕ) (r : ℕ → ℕ) (t : ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0) :
    joint maskLaw A t (fun a => lg (Read.den A r a.1 0 a.1 a.2)) =
      chargeAll A r t / Real.log 2 := by
  have local_eq (x : ℕ) (h : x ∈ A) :
      mean maskLaw x t (fun w => lg (Read.den A r x 0 x w)) =
      (∑ i ∈ range t, price (Read.signedBias A r x i) (t-1-i) x) / Real.log 2 := by
    rw [← log_den_mean A r x t x (hx x h)]
    simp only [mean,lg,div_eq_mul_inv,sum_mul,mul_assoc]
  unfold joint avg
  simp only [chargeAll,charge,avg]
  rw [sum_congr (s₁ := A) rfl local_eq]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

#print axioms charge_eq
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
