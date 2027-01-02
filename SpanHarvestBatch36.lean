module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack36At36 : Lite.pack wires 36 1 = true := by decide +kernel

theorem pack36 : Lite.pack wires 36 1 = true :=
  pack36At36

#print axioms pack36
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
