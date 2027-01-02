module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack46At46 : Lite.pack wires 46 1 = true := by decide +kernel

theorem pack46 : Lite.pack wires 46 1 = true :=
  pack46At46

#print axioms pack46
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
