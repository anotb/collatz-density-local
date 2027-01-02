module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack63At63 : Lite.pack wires 63 1 = true := by decide +kernel

theorem pack63 : Lite.pack wires 63 1 = true :=
  pack63At63

#print axioms pack63
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
