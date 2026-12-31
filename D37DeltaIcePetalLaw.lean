module
public import D37DeltaIcePetalCore
public import D37DeltaIceGridWave
public import D37DeltaIceGridLevels

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Petal

theorem gridSound : GridSound := by
  intro m v z h
  exact Clip.Grid5.sound Clip.Grid5.allRows h.1 h.2.1 h.2.2

theorem route (G : Finset ℕ) : Law51 (Summit.Cell G 1560) :=
  routeCore gridSound G

#print axioms route
end CollatzLocal.Narrow.DensityRoute.Port.Petal
end
end
