module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack43At43 : Lite.pack wires 43 1 = true := by decide +kernel

theorem pack43 : Lite.pack wires 43 1 = true :=
  pack43At43

#print axioms pack43
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
