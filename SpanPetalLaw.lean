module
public import SpanPetalCore
public import D37DeltaIcePetalLaw

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanPetal

/-- A verified mask upgrade suffices wherever a packet selects the larger radius. -/
theorem route {M : ℕ → ℕ} (hM : Masks M) (G : Finset ℕ) :
    Law51 M (Summit.Cell G 1560) :=
  routeCore Petal.gridSound hM G

#print axioms route
end CollatzLocal.Narrow.DensityRoute.Port.SpanPetal
end
end
