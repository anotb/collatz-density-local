module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack75At75 : Lite.pack wires 75 1 = true := by decide +kernel

theorem pack75 : Lite.pack wires 75 1 = true :=
  pack75At75

#print axioms pack75
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
