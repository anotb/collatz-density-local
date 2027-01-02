module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack29At29 : Lite.pack wires 29 1 = true := by decide +kernel

theorem pack29 : Lite.pack wires 29 1 = true :=
  pack29At29

#print axioms pack29
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
