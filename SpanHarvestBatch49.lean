module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack49At49 : Lite.pack wires 49 1 = true := by decide +kernel

theorem pack49 : Lite.pack wires 49 1 = true :=
  pack49At49

#print axioms pack49
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
