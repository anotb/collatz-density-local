module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack40At40 : Lite.pack wires 40 1 = true := by decide +kernel

theorem pack40 : Lite.pack wires 40 1 = true :=
  pack40At40

#print axioms pack40
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
