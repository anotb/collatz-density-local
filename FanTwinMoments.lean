module
public import FanTwinBounds
public import FanTideMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Two-step probes with optional parity signs on the preceding marks. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

abbrev Probe := ℕ → Bool → Bool → ℝ

def local2 (f : Probe) (y : ℕ) : ℝ :=
  mean maskLaw y 2 (fun w => f y (w.headD false) ((w.drop 1).headD false))

def pair (f : Probe) (alt : Bool) (n x : ℕ) : ℝ :=
  mean maskLaw x n (fun w =>
    (if alt then (-1:ℝ)^rank w else 1) * local2 f (walk x w))

def dsq : Probe := fun y v u => diag y v u ^ 2
def rsq : Probe := fun y v u => side y v u ^ 2
def cross : Probe := fun y v u => diag y v u * side y v u
def sign (up : Bool) : ℝ := if up then 1 else -1
def mix2 (y : ℕ) (a b : ℝ) := maskLaw y false * a + maskLaw y true * b

theorem local2_eq (f : Probe) (x : ℕ) :
    local2 f x = mix2 x
      (mix2 (move x false) (f x false false) (f x false true))
      (mix2 (move x true) (f x true false) (f x true true)) := by
  unfold local2
  rw [mean_step,mean_step,mean_step]
  simp [mix2,expected_const maskFair]

theorem pair_zero (f : Probe) (alt : Bool) (x : ℕ) :
    pair f alt 0 x = local2 f x := by
  simp [pair,mean,words,prob,mass,walk,rank]


theorem pair_step (f : Probe) (alt : Bool) (n x : ℕ) :
    pair f alt (n+1) x = mix2 x (pair f alt n (move x false))
       ((if alt then -1 else 1) * pair f alt n (move x true)) := by
  simp only [pair,mix2]
  rw [mean_step]
  cases alt <;> simp [rank,bit,pow_add,walk,mean,sum_neg_distrib]

def directed (f g : Probe) (a b : ℝ) (n : ℕ) (flip : Bool) (x : ℕ) : ℝ :=
  (1073741824:ℝ)/2 * (1 + a * pair f false n x + b * sign flip * pair g true n x)

theorem directed_step (f g : Probe) (a b : ℝ) (n : ℕ) (flip : Bool) (x : ℕ) :
    directed f g a b (n+1) flip x = mix2 x
      (directed f g a b n flip (move x false))
      (directed f g a b n (!flip) (move x true)) := by
  have h := maskFair.total x
  cases flip <;> simp only [directed,pair_step,mix2,sign,Bool.not_false,
    Bool.not_true,Bool.false_eq_true,↓reduceIte] <;> linarith only [h]

end Twin

end Tide
#print axioms Tide.Twin.local2_eq
#print axioms Tide.Twin.pair_step
#print axioms Tide.Twin.directed_step
end CollatzLocal.TritCube.Path.Fan
end
end
