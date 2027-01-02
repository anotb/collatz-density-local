module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack47At47 : Lite.pack wires 47 1 = true := by decide +kernel

theorem pack47 : Lite.pack wires 47 1 = true :=
  pack47At47

#print axioms pack47
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
