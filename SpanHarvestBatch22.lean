module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack22At22 : Lite.pack wires 22 1 = true := by decide +kernel

theorem pack22 : Lite.pack wires 22 1 = true :=
  pack22At22

#print axioms pack22
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
