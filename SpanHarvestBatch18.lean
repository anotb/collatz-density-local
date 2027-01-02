module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack18At18 : Lite.pack wires 18 1 = true := by decide +kernel

theorem pack18 : Lite.pack wires 18 1 = true :=
  pack18At18

#print axioms pack18
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
