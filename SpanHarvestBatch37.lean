module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack37At37 : Lite.pack wires 37 1 = true := by decide +kernel

theorem pack37 : Lite.pack wires 37 1 = true :=
  pack37At37

#print axioms pack37
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
