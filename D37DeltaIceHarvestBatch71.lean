module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack71At71 : Lite.pack wires 71 1 = true := by decide +kernel

theorem pack71 : Lite.pack wires 71 1 = true :=
  pack71At71

#print axioms pack71
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
