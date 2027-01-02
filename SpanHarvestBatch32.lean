module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack32At32 : Lite.pack wires 32 1 = true := by decide +kernel

theorem pack32 : Lite.pack wires 32 1 = true :=
  pack32At32

#print axioms pack32
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
