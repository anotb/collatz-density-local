module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack68At68 : Lite.pack wires 68 1 = true := by decide +kernel

theorem pack68 : Lite.pack wires 68 1 = true :=
  pack68At68

#print axioms pack68
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
