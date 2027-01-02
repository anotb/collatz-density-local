module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack34At34 : Lite.pack wires 34 1 = true := by decide +kernel

theorem pack34 : Lite.pack wires 34 1 = true :=
  pack34At34

#print axioms pack34
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
