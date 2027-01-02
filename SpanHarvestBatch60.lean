module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack60At60 : Lite.pack wires 60 1 = true := by decide +kernel

theorem pack60 : Lite.pack wires 60 1 = true :=
  pack60At60

#print axioms pack60
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
