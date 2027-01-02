module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack50At50 : Lite.pack wires 50 1 = true := by decide +kernel

theorem pack50 : Lite.pack wires 50 1 = true :=
  pack50At50

#print axioms pack50
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
