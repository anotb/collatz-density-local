module
public import FanGaleGroup
public import FanTideReadTree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use the next observed bit when paying for the current guess. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

def p (x : ℕ) (v u : Bool) := maskP (move x v) u
def diag (x : ℕ) (v u : Bool) := (1-p x v u) * edgeB x v
def diagonal (x : ℕ) (v u : Bool) := p x v u * edgeB x v
def side (x : ℕ) (v u : Bool) :=
  (1-p x v u) * Read.chi (Read.undo (move (move x v) u) (!u))

def z (A : Finset ℕ) (r : ℕ → ℕ) (i x : ℕ) := bias A r i (r x % 2^i)
def peer (A : Finset ℕ) (r : ℕ → ℕ) (i x : ℕ) :=
  bias A r (i+1) (r x % 2^i + bit (!(digit (r x) i)) * 2^i)
def mult (A : Finset ℕ) (r : ℕ → ℕ) (i x : ℕ) : ℝ :=
  2/5 * (1 - Read.signedBias A r x i)

def lift (A : Finset ℕ) (r : ℕ → ℕ) (i x : ℕ) (s : ℝ)
    (y : ℕ) (v u : Bool) : ℝ :=
  mult A r i x * sg (digit (r x) (i+1)) *
    (z A r (i+1) x * diag y v u +
      sg (digit (r x) i) * peer A r i x * s * side y v u)

def boost (A : Finset ℕ) (r : ℕ → ℕ) (x i j k y : ℕ) : List Bool → ℝ
  | [] => 1
  | [_v] => 1
  | v :: u :: w =>
      (if 71 ≤ j then 1 + lift A r (i+w.length) x ((-1:ℝ)^k) y v u else 1) *
      boost A r x i (j+1) (k+bit v) (move y v) (u::w)

def decode (l t : ℕ) (A : Finset ℕ) (a : Item) : ℝ :=
   Read.decode l t A a * if rank a.2 + 5 ≤ l then boost A (code l t) a.1 0 0 0 a.1 a.2 else 1

def rebate (A : Finset ℕ) (r : ℕ → ℕ) (i j x : ℕ) : ℝ :=
  mean maskLaw x j (fun w => mean maskLaw (walk x w) 2 (fun a =>
    Real.log (1 + lift A r i x ((-1:ℝ)^rank w) (walk x w)
      (a.headD false) ((a.drop 1).headD false))))

def cut (A : Finset ℕ) (r : ℕ → ℕ) (i j : ℕ) : ℝ :=
  if i = 0 ∨ j < 71 then 0 else avg A (rebate A r (i-1) j)

def paid (A : Finset ℕ) (r : ℕ → ℕ) (i j : ℕ) : ℝ :=
  charge A r i j - cut A r i j

def paidAll (A : Finset ℕ) (r : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ i ∈ range t, paid A r i (t-1-i)

end Twin

end Tide
#print axioms Tide.Twin.boost
#print axioms Tide.Twin.lift
#print axioms Tide.Twin.paidAll
end CollatzLocal.TritCube.Path.Fan
end
end
