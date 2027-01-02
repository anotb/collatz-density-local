module
public import FanTideWin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Information carried by the trits already reached at an intermediate date. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Gale
open Forecast

abbrev View := ℕ × ℕ

def level (R k : ℕ) := max 5 (R-k)

def view (R : ℕ) (a : Item) : View :=
  (rank a.2, walk a.1 a.2 % 3^level R (rank a.2))

def lap (r : ℕ → ℕ) (b R : ℕ) (a : Item) : ℕ :=
  (num a.2 + (3^R-1) - r a.1 / 2^b) / 3^R

/-- Reference price on pairs at the cut, in the original forward bit order. -/
def ticket (A : Finset ℕ) (r : ℕ → ℕ) (b J R : ℕ) (a : Item) : ℝ :=
  (1 / ((J:ℝ)+1)) * Roll.turnPrior (lap r b R a) *
    (1 / (3:ℝ)^level R (rank a.2)) *
    (Read.amount A r b J a / (A.card : ℝ))

def stake (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) (L m : ℝ) (x : ℕ) : ℝ :=
  Read.signedBias A r x i * m / L -
    Real.log (Real.cosh (bias A r i (r x%2^i) * m / L))

def wager (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) (L m : ℝ) (x : ℕ) : ℝ :=
  stake A r i L m x - Real.log (1 + Read.signedBias A r x i)

def earned (A : Finset ℕ) (r : ℕ → ℕ) (lo hi : ℕ)
    (L : ℝ) (M : ℕ → View → ℝ) (x : ℕ) (v : View) : ℝ :=
  ∑ i ∈ Ico lo hi, wager A r i L (M i v) x

def total (A : Finset ℕ) (r : ℕ → ℕ) (lo hi t : ℕ) :=
  ∑ i ∈ Ico lo hi, charge A r i (t-1-i)

def history (A : Finset ℕ) (r : ℕ → ℕ) (b J : ℕ) :=
  joint maskLaw A J (fun a => Real.log (Read.den A r a.1 b a.1 a.2))

end Gale

end Tide
#print axioms Tide.Gale.view
#print axioms Tide.Gale.ticket
#print axioms Tide.Gale.earned
#print axioms Tide.Gale.history
end CollatzLocal.TritCube.Path.Fan
end
end
