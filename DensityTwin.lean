module
public import FanTwinGo
public import FanTidePack
public import FanTwinQuad
public import FanTwinCap
public import FanTwinPack

/-! A fast-start count at every cutoff with the same two logarithmic clocks. -/
public section
namespace CollatzInterval
open CollatzLocal.Narrow.DensityRoute CollatzLocal.Narrow.DensityRoute.Port
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 700000

/-- A linear lower bound, with no rounding loss, starting at the first
cutoff after the empty band at three. -/
theorem density_twin (N : ℕ) (hN : 4 ≤ N) : N ≤ 2^25715 * D N := by
  let : CollatzLocal.TritCube.Path.Fan.Tide.Pack.HighBounds :=
    ⟨CollatzLocal.TritCube.Path.Fan.Tide.Pack.bound1,
      CollatzLocal.TritCube.Path.Fan.Tide.Pack.bound2,
      CollatzLocal.TritCube.Path.Fan.Tide.Pack.bound3⟩
  have hv : CollatzLocal.TritCube.Path.Fan.Tide.Twin.Valid :=
    CollatzLocal.TritCube.Path.Fan.Tide.Twin.valid_of_caps
      CollatzLocal.TritCube.Path.Fan.Twin.Pack.logical_le
      CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad.logical_le
      CollatzLocal.TritCube.Path.Fan.Twin.Pack.bound
      CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad.logical_cap
  exact TwinEnd.finish hv N hN

/-- The lower bound with integer division holds at every cutoff. -/
theorem all_cutoffs_twin (N : ℕ) : N / 2^25715 ≤ D N := by
  apply divide
  apply RidgeCount.rounded (P:=25715) (N:=N) (by decide)
  intro hN
  rw [← agrees]
  exact density_twin N hN

/-- The K4 threshold, with the same starts and deadlines. -/
theorem k4_twin (N : ℕ) : N / 2^65536 ≤ D N := by
  refine (Nat.div_le_div_left ?_ (Nat.two_pow_pos 25715)).trans (all_cutoffs_twin N)
  exact Nat.pow_le_pow_right (by decide) (by decide)

#print axioms density_twin
#print axioms all_cutoffs_twin
#print axioms k4_twin
end CollatzInterval

namespace CollatzLocal
open Finset CollatzPosDens

/-- The same estimate with the ordinary and accelerated tests. -/
theorem localized_density_twin (N : ℕ) :
    ⌊(1 / 2 ^ (25715 : ℕ) : ℚ) * N⌋₊ ≤
    #{x ∈ range N | N < 3*x ∧ Odd x ∧
      ReachWithin collatz 1 x ⌊(10.42818 : ℝ) * Real.log x⌋₊ ∧
      ReachWithin collatzAccel 1 x ⌊(3.47606 : ℝ) * Real.log x⌋₊} :=
  Narrow.DensityRoute.Port.RidgeCount.rounded (P:=25715) (N:=N) (by decide)
    (fun h => by rw [← CollatzInterval.agrees]; exact CollatzInterval.density_twin N h)

#print axioms localized_density_twin
end CollatzLocal
end
