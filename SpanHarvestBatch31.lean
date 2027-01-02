module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack31At31 : Lite.pack wires 31 1 = true := by decide +kernel

theorem pack31 : Lite.pack wires 31 1 = true :=
  pack31At31

#print axioms pack31
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
