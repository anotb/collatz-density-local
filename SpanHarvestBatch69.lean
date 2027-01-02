module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack69At69 : Lite.pack wires 69 1 = true := by decide +kernel

theorem pack69 : Lite.pack wires 69 1 = true :=
  pack69At69

#print axioms pack69
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
