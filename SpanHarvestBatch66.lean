module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack66At66 : Lite.pack wires 66 1 = true := by decide +kernel

theorem pack66 : Lite.pack wires 66 1 = true :=
  pack66At66

#print axioms pack66
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
