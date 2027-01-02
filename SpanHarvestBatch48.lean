module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack48At48 : Lite.pack wires 48 1 = true := by decide +kernel

theorem pack48 : Lite.pack wires 48 1 = true :=
  pack48At48

#print axioms pack48
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
