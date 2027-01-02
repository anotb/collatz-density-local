module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack17At17 : Lite.pack wires 17 1 = true := by decide +kernel

theorem pack17 : Lite.pack wires 17 1 = true :=
  pack17At17

#print axioms pack17
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
