module

public import Level.Count.Power.PowerCells
public import Level.Count.Power.PowerSigned
public import Level.Count.Power.PowerChunkZero
public import Level.Count.Power.PowerChunkOne
public import Level.Count.Power.PowerChunkTwo
public import Level.Count.Power.PowerPanels

/-!
# Extension of the early profile to every primitive conductor

The dyadic orbit and all scalar rectangles are checked here. The
remaining transform hypothesis is confined to depths at most 190.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Orbit
theorem Orbit.verified : OrbitTests :=
  tests_of_tables (T := rowData) (U := chunkData)
    (RangeTests.three signed0 signed1 signed2)
    (RangeTests.three chunks0 chunks1 chunks2)
    (RangeTests.three panels0 panels1 panels2)

namespace PowerTile

theorem grid : Grid := covered ready115 ready175 ready230 ready285 ready360 ready400

theorem Early.mixed (h : Early) : MixedProfile := mixed_of_early h grid Orbit.verified

theorem Early.primitive (h : Early) : PrimitiveProfile := h.mixed.primitive

theorem Early.power (h : Early) (s : ℕ) (hs : 435 ≤ s)
    (x : CollatzPosDens.ResidueGroup s) (hx : IsUnit x) :
    ‖CollatzPosDens.refLawDft s x‖ ^ 2 ≤ 2.462517 / (s : ℝ) ^ 5 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.primitive s x hx) 2).trans ?_
  rw [div_pow,one_pow]
  exact (unmarkedWeight_fifths hs).2

end PowerTile
end CollatzLocal.Narrow
end
