module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack61At61 : Lite.pack wires 61 1 = true := by decide +kernel

theorem pack61 : Lite.pack wires 61 1 = true :=
  pack61At61

#print axioms pack61
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
