module
public import FanChainDefs

/-! A second observation of the input, in addition to the low binary prefix. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset

def tritClass (A : Finset ℕ) (R j : ℕ) : Finset ℕ :=
  A.filter (fun x => x%3^R = j)

def observedBits (A : Finset ℕ) (r : ℕ → ℕ) (R i : ℕ) : ℝ :=
  avg A (fun x => Forecast.bits (tritClass A R (x%3^R)) r i)

theorem observedBits_nonneg (A : Finset ℕ) (r : ℕ → ℕ) (R i : ℕ) :
    0 ≤ observedBits A r R i :=
  div_nonneg (sum_nonneg fun _ _ => Forecast.bits_nonneg _ _ _) (Nat.cast_nonneg _)

#print axioms observedBits_nonneg
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
