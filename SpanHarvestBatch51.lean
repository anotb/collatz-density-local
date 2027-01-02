module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack51At51 : Lite.pack wires 51 1 = true := by decide +kernel

theorem pack51 : Lite.pack wires 51 1 = true :=
  pack51At51

#print axioms pack51
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
