module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack30At30 : Lite.pack wires 30 1 = true := by decide +kernel

theorem pack30 : Lite.pack wires 30 1 = true :=
  pack30At30

#print axioms pack30
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
