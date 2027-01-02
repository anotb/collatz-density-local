module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack44At44 : Lite.pack wires 44 1 = true := by decide +kernel

theorem pack44 : Lite.pack wires 44 1 = true :=
  pack44At44

#print axioms pack44
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
