module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack45At45 : Lite.pack wires 45 1 = true := by decide +kernel

theorem pack45 : Lite.pack wires 45 1 = true :=
  pack45At45

#print axioms pack45
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
