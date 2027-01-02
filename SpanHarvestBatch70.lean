module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack70At70 : Lite.pack wires 70 1 = true := by decide +kernel

theorem pack70 : Lite.pack wires 70 1 = true :=
  pack70At70

#print axioms pack70
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
