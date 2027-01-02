module
public import FanTwinRebateMom
public import FanTwinLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Per-start saving from the adjacent pair, retaining signs through the average. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Look
open scoped Classical
set_option maxHeartbeats 1850000

private def lowerPoly (m c a b D R X Y Z : ℝ) : ℝ :=
  m*c*(a*D+b*R) + (-(82/100)*m^2)*(a^2*X + b^2*Y + 2*a*b*Z)

private theorem polynomial {m c a b s d g : ℝ} (hc : c^2 = 1) (hs : s^2 = 1)
    (ht : |m*c*(a*d+b*s*g)| ≤ 544/1000) :
    lowerPoly m c a b d (s*g) (d^2) (g^2) (s*(d*g)) ≤
      Real.log (1 + m*c*(a*d+b*s*g)) := by
  refine le_trans (le_of_eq ?_) (log_lower ht)
  rw [lowerPoly,mul_pow (m*c),mul_pow m c,hc,add_sq,
    mul_pow (b*s) g,mul_pow b s,hs]
  ring

private theorem sg_square (b : Bool) : sg b ^ 2 = 1 := by
  cases b <;> norm_num [sg]

private theorem raw_rebate (A : Finset ℕ) (r : ℕ → ℕ) (i j x : ℕ) (hx : x%3 ≠ 0) :
    lowerPoly (mult A r i x) (sg (digit (r x) (i+1)))
      (z A r (i+1) x) (sg (digit (r x) i)*peer A r i x)
      (pair diag false j x) (pair side true j x) (pair dsq false j x)
      (pair rsq false j x) (pair cross true j x) ≤ rebate A r i j x := by
  let f (w a : List Bool) (P : Probe) :=
    P (walk x w) (a.headD false) ((a.drop 1).headD false)
  let cost (w a : List Bool) := lowerPoly (mult A r i x) (sg (digit (r x) (i+1)))
      (z A r (i+1) x) (sg (digit (r x) i)*peer A r i x)
      (f w a diag) ((-1:ℝ)^rank w*f w a side) (f w a dsq)
      (f w a rsq) ((-1:ℝ)^rank w*f w a cross)
  have he : mean maskLaw x j (fun w => mean maskLaw (walk x w) 2 (cost w)) ≤
      rebate A r i j x := by
    refine expected_mono maskFair fun w _ hw => expected_mono maskFair fun a ha hgood => ?_
    have hy := walk_unit hx hw
    have hs : |(-1:ℝ)^rank w| = 1 := by rw [abs_pow,abs_neg,abs_one,one_pow]
    have hs2 : ((-1:ℝ)^rank w)^2 = 1 := by rw [←sq_abs,hs,one_pow]
    have hn := (mem_words _ _).mp ha
    cases a with
    | nil => simp at hn
    | cons v a =>
      cases a with
      | nil => simp at hn
      | cons u a =>
        have hbound := lift_abs A r i x hs.le hy hgood.1 hgood.2.1
        unfold lift at hbound
        exact polynomial (sg_square (digit (r x) (i+1))) hs2 hbound
  refine le_trans (le_of_eq ?_) he
  simp only [cost,f,lowerPoly,pair,local2,Bool.false_eq_true,↓reduceIte,one_mul,
    expected_add,expected_mul]

theorem rebate_le (A : Finset ℕ) (r : ℕ → ℕ) (i j x : ℕ)
    (hx : x%3 ≠ 0) (hb : Rows j x) :
    mult A r i x * sg (digit (r x) (i+1)) *
      (z A r (i+1) x * (moment 1 j x - pair diagonal false j x) +
        sg (digit (r x) i) * peer A r i x * pair side true j x) -
      (82/100)*(342/10000) * mult A r i x ^ 2 *
        (z A r (i+1) x ^ 2 + peer A r i x ^ 2) ≤ rebate A r i j x := by
  refine le_trans ?_ (raw_rebate A r i j x hx)
  have hq := quad_mean hb (z A r (i+1) x) (sg (digit (r x) i)*peer A r i x)
  rw [lowerPoly,diag_mean]
  rw [mul_pow (sg _) _,sg_square,one_mul] at hq
  rw [mul_pow (sg _) _,sg_square,one_mul]
  have hm : 0 ≤ 82/100*mult A r i x ^ 2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hq hm]

#print axioms rebate_le

end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
