module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack55At55 : Lite.pack wires 55 1 = true := by decide +kernel

theorem pack55 : Lite.pack wires 55 1 = true :=
  pack55At55

#print axioms pack55
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
