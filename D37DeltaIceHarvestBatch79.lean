module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack79At79 : Lite.pack wires 79 1 = true := by decide +kernel

theorem pack79 : Lite.pack wires 79 1 = true :=
  pack79At79

#print axioms pack79
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
