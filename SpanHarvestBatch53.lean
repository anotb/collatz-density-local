module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack53At53 : Lite.pack wires 53 1 = true := by decide +kernel

theorem pack53 : Lite.pack wires 53 1 = true :=
  pack53At53

#print axioms pack53
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
