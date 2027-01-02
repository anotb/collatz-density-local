module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack57At57 : Lite.pack wires 57 1 = true := by decide +kernel

theorem pack57 : Lite.pack wires 57 1 = true :=
  pack57At57

#print axioms pack57
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
