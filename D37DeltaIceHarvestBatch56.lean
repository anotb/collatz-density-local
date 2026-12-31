module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack56At56 : Lite.pack wires 56 1 = true := by decide +kernel

theorem pack56 : Lite.pack wires 56 1 = true :=
  pack56At56

#print axioms pack56
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
