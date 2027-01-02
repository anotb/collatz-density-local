module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack67At67 : Lite.pack wires 67 1 = true := by decide +kernel

theorem pack67 : Lite.pack wires 67 1 = true :=
  pack67At67

#print axioms pack67
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
