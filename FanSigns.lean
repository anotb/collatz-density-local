module
public import FanCore
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The current and forecast digit with a symmetric Boolean mask. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

namespace Look

def q (u : Bool) : ℝ := if u then 152/1000 else 848/1000
def sg (u : Bool) : ℝ := if u then -1 else 1
def b : ℝ := 696/1000
def probBit (z : ℝ) (u : Bool) : ℝ := (1+sg u * z)/2
def expBit (z : ℝ) (f : Bool → ℝ) : ℝ :=
  probBit z false * f false + probBit z true * f true

def post (z : ℝ) (d u : Bool) : ℝ :=
  (1+sg d*z)*q u / (1+sg d*sg u*b*z)

def high (z : ℝ) (y : Bool → ℝ) (d a v u : Bool) (R : ℝ) : ℝ :=
  sg a * (sg v * post z d u * y d -
    sg d * R * (1-post z d u) * y (!d))

def price (z : ℝ) (y : Bool → ℝ) (d a v u : Bool) (R : ℝ) : ℝ :=
  Real.log (1+b*high z y d a v u R)

def two (z : ℝ) (y : Bool → ℝ) (d a v u : Bool) : ℝ :=
  (price z y d a v u 1 + price z y d a v u (-1))/2

def diff (z : ℝ) (y : Bool → ℝ) (d a v u : Bool) : ℝ :=
  (price z y d a v u 1 - price z y d a v u (-1))/2

def ideal (z : ℝ) (y : Bool → ℝ) (d a : Bool) : ℝ :=
  ∑ v : Bool, ∑ u : Bool, q v * q u * two z y d a v u

def amp (z : ℝ) (y : Bool → ℝ) (d u : Bool) : ℝ :=
  post z d u * |y d| + (1 - post z d u) * |y (!d)|

def debit (z : ℝ) (y : Bool → ℝ) (d a : Bool) :=
  ideal z y d a + 121/100000 * (amp z y d false + amp z y d true)

def entropy (u : ℝ) : ℝ := ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))/2
def reserve (z : ℝ) : ℝ := 304/10000*z^4

theorem q_pos (e : Bool) : 0 < q e := by cases e <;> norm_num [q]
theorem q_sum : q false + q true = 1 := by norm_num [q]

end Look
#print axioms Look.q_pos
#print axioms Look.debit
end CollatzLocal.TritCube.Path.Fan
end
end
