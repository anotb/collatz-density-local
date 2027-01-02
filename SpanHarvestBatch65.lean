module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack65At65 : Lite.pack wires 65 1 = true := by decide +kernel

theorem pack65 : Lite.pack wires 65 1 = true :=
  pack65At65

#print axioms pack65
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
