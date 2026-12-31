module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack38At38 : Lite.pack wires 38 1 = true := by decide +kernel

theorem pack38 : Lite.pack wires 38 1 = true :=
  pack38At38

#print axioms pack38
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
