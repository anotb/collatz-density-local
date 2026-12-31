module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Center

open Finset Real

/-- Unnormalized count of expanded integer levels. -/
def levels (s : Finset ℤ) (F : ℕ → ℝ) (u : ℤ → ℕ) (m : ℕ) : ℝ :=
  ∑ t ∈ range m, F (s.filter fun i => t < u i).card

#print axioms levels

end CollatzLocal.Narrow.DensityRoute.Port.Center
end
end
