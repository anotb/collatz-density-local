module
public import FanTideReadDefs
public import FanSoloRatesDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Moment and prediction scores of the .32 law, in forward bit order. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide

def edgeB (x : ℕ) (e : Bool) : ℝ := Read.B x e

def reward (k x : ℕ) : ℝ :=
  maskLaw x false * edgeB x false ^ k + maskLaw x true * edgeB x true ^ k

def moment (k t x : ℕ) : ℝ := ((Solo.step maskLaw)^[t] (reward k)) x

def normScore (v : ℝ) (x : ℕ) : ℝ :=
  maskLaw x false * Real.log (1+edgeB x false*v) +
  maskLaw x true * Real.log (1+edgeB x true*v)

def price (v : ℝ) (j x : ℕ) : ℝ := ((Solo.step maskLaw)^[j] (normScore v)) x

def charge (A : Finset ℕ) (r : ℕ → ℕ) (i j : ℕ) : ℝ :=
  avg A (fun x => price (Read.signedBias A r x i) j x)

def chargeAll (A : Finset ℕ) (r : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ i ∈ range t, charge A r i (t-1-i)

end Tide
#print axioms Tide.edgeB
#print axioms Tide.moment
#print axioms Tide.chargeAll
end CollatzLocal.TritCube.Path.Fan
end
end
