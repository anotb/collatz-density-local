module
public import FanTwinSumPrefix
public import FanTideSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the overlapping pairs in inverse order. At each forward bit
exactly one pair contributes, except for bit zero and the initial 71 dates. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
set_option maxHeartbeats 1800000

def PositiveAlong (A : Finset ℕ) (r : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ (j k : ℕ) {y : ℕ} {w : List Bool}, y%3 ≠ 0 → good y w →
    0 < boost A r x 0 j k y w

private theorem first_factor (A : Finset ℕ) (r : ℕ → ℕ) (x j k y : ℕ)
    (v : Bool) (w : List Bool) (hy : y%3 ≠ 0) (hw : good y (v::w))
    (pos : PositiveAlong A r x) :
    Real.log (boost A r x 0 j k y (v::w)) =
      Real.log (boost A r x 0 (j+1) (k+bit v) (move y v) w) +
      atBit A r x j k y 0 w.length (v::w) := by
  cases w with
  | nil => simp [boost,atBit]
  | cons u w =>
    have hh := pos j k hy hw
    have ht := pos (j+1) (k+bit v) (next_unit hy hw.1) hw.2
    rw [boost] at hh ⊢
    have hf := pos_of_mul_pos_left hh ht.le
    rw [Real.log_mul hf.ne' ht.ne',add_comm]
    by_cases hj : 71 ≤ j
    · simp [hj,atBit,samplePair,Nat.not_lt_of_ge hj]
    · simp [hj,atBit,Nat.lt_of_not_ge hj]

private theorem log_terms (A : Finset ℕ) (r : ℕ → ℕ) (x j k y : ℕ)
    (w : List Bool) (hy : y%3 ≠ 0) (hw : good y w) (pos : PositiveAlong A r x) :
    Real.log (boost A r x 0 j k y w) =
      ∑ i ∈ range w.length, atBit A r x j k y (w.length-1-i) i w := by
  induction w generalizing j k y with
  | nil => simp [boost]
  | cons v w ih =>
    rw [first_factor A r x j k y v w hy hw pos,ih _ _ _ (next_unit hy hw.1) hw.2,
      List.length_cons,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show w.length-i = (w.length-1-i)+1 by omega]
    simp only [atBit,samplePair,show j + (w.length-1-i+1) = j+1+(w.length-1-i) by omega]

private theorem mean_log (A : Finset ℕ) (r : ℕ → ℕ) (x t : ℕ) (hx : x%3 ≠ 0)
    (pos : PositiveAlong A r x) :
    mean maskLaw x t (fun w => Real.log (boost A r x 0 0 0 x w)) =
      ∑ i ∈ range t, due A r x i (t-1-i) := by
  calc
    _ = ∑ i ∈ range t, mean maskLaw x t (atBit A r x 0 0 x (t-1-i) i) := by
      simp only [mean]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun w hw => ?_
      rw [← mul_sum]
      rcases (prob_nn maskFair x w).eq_or_lt with hz|hp
      · rw [← hz,zero_mul,zero_mul]
      rw [log_terms A r x 0 0 x w hx (prob_good maskFair _ _ hp) pos,(mem_words t w).mp hw]
    _ = _ := sum_congr rfl fun i hi =>
      bit_mean A r x i (t-1-i) t (by have := mem_range.mp hi; omega)

theorem boost_eq (A : Finset ℕ) (r : ℕ → ℕ) (t : ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0) (pos : ∀ x ∈ A, PositiveAlong A r x) :
    joint maskLaw A t (fun a => lg (boost A r a.1 0 0 0 a.1 a.2)) =
      (∑ i ∈ range t, cut A r i (t-1-i)) / Real.log 2 := by
  have local_eq (x : ℕ) (h : x ∈ A) :
      mean maskLaw x t (fun w => lg (boost A r x 0 0 0 x w)) =
      (∑ i ∈ range t, due A r x i (t-1-i)) / Real.log 2 := by
    rw [← mean_log A r x t (hx x h) (pos x h)]
    simp only [mean,lg,div_eq_mul_inv,sum_mul,mul_assoc]
  simp only [← avg_due,joint,avg]
  rw [sum_congr (s₁:=A) rfl local_eq]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

theorem paid_eq (A : Finset ℕ) (r : ℕ → ℕ) (t : ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0) (pos : ∀ x ∈ A, PositiveAlong A r x) :
    joint maskLaw A t (fun a => lg (Read.den A r a.1 0 a.1 a.2)) -
      joint maskLaw A t (fun a => lg (boost A r a.1 0 0 0 a.1 a.2)) =
      paidAll A r t / Real.log 2 := by
  rw [charge_eq A r t hx,boost_eq A r t hx pos,paidAll]
  simp only [chargeAll,paid,sum_sub_distrib,sub_div]

#print axioms boost_eq
#print axioms paid_eq
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
