module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack62At62 : Lite.pack wires 62 1 = true := by decide +kernel

theorem pack62 : Lite.pack wires 62 1 = true :=
  pack62At62

#print axioms pack62
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
