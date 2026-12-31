module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack52At52 : Lite.pack wires 52 1 = true := by decide +kernel

theorem pack52 : Lite.pack wires 52 1 = true :=
  pack52At52

#print axioms pack52
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
