module
public import FanTwinDefs

/-! A prediction may use the binary prefix and the fixed intermediate view.
The predicted multiplier already includes any chosen bias factor. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Forecast

def stake (r : ℕ → ℕ) (i : ℕ) (L m : ℝ) (x : ℕ) : ℝ :=
  Look.sg (digit (r x) i) * m / L - Real.log (Real.cosh (m/L))

def bet (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) (L m : ℝ) (x : ℕ) : ℝ :=
  stake r i L m x - Real.log (1 + Read.signedBias A r x i)

def earned (A : Finset ℕ) (r : ℕ → ℕ) (lo hi : ℕ)
    (L : ℝ) (M : ℕ → ℕ → Gale.View → ℝ) (x : ℕ) (v : Gale.View) : ℝ :=
  ∑ i ∈ Ico lo hi, bet A r i L (M i (r x % 2^i) v) x

def total (A : Finset ℕ) (r : ℕ → ℕ) (lo hi t : ℕ) : ℝ :=
  ∑ i ∈ Ico lo hi, charge A r i (t-1-i)

#print axioms stake
#print axioms earned
#print axioms total
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
