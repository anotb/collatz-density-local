module
public import FanTwinMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform mean and second-moment estimates for a pair of successive observations. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

def squareAt (q : Bool) : Probe := if q then rsq else dsq

structure Rows (j x : ℕ) : Prop where
  linear : |pair diagonal false j x - 7315/100000| + |pair side true j x| ≤ 733/100000
  quad : ∀ q, pair (squareAt q) false j x + |pair cross true j x| ≤ 342/10000


theorem persists (F G : Probe) (a c : ℝ)
    (initial : ∀ y, y%3 ≠ 0 → a * pair F false 71 y + |pair G true 71 y| ≤ c)
    (j x : ℕ) (hj : 71 ≤ j) (hx : x%3 ≠ 0) :
    a * pair F false j x + |pair G true j x| ≤ c := by
  induction j,hj using Nat.le_induction generalizing x with
  | base => exact initial x hx
  | succ j hj ih =>
    have f (u : Bool) :
        maskLaw x u * (a * pair F false j (move x u) + |pair G true j (move x u)|)
        ≤ maskLaw x u * c := by
      rcases (maskFair.nn x u).eq_or_lt with he|hp
      · rw [←he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (ih _ (next_unit hx (maskFair.action x u hp))) hp.le
    rw [pair_step,pair_step,mix2,mix2]
    simp only [Bool.false_eq_true,↓reduceIte,one_mul]
    refine le_trans (add_le_add_right (abs_add_le _ _) _) ?_
    simp only [abs_mul,abs_of_nonneg (maskFair.nn x false),abs_of_nonneg (maskFair.nn x true),abs_neg,abs_one,one_mul]
    linarith only [f false,f true,congrArg (fun s : ℝ => s*c) (maskFair.total x)]

def Valid := ∀ j x, 71 ≤ j → x%3 ≠ 0 → Rows j x


theorem propagate (h : ∀ x, x%3≠0 → Rows 71 x) : Valid := by
  intro j x hj hx
  constructor
  · have hp := persists diagonal side 1 (8048/100000) (fun y hy => by
      have h0 := (h y hy).linear
      linarith only [h0,le_abs_self (pair diagonal false 71 y - 7315/100000)]) j x hj hx
    have hm := persists diagonal side (-1) (-6582/100000) (fun y hy => by
      have h0 := (h y hy).linear
      linarith only [h0,neg_le_abs (pair diagonal false 71 y - 7315/100000)]) j x hj hx
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [hp,hm]
  · intro q
    simpa only [one_mul] using persists (squareAt q) cross 1 (342/10000)
      (fun y hy => by simpa only [one_mul] using (h y hy).quad q) j x hj hx

end Twin

end Tide
#print axioms Tide.Twin.propagate
end CollatzLocal.TritCube.Path.Fan
end
end
