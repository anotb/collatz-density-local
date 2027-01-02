module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack58At58 : Lite.pack wires 58 1 = true := by decide +kernel

theorem pack58 : Lite.pack wires 58 1 = true :=
  pack58At58

#print axioms pack58
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
