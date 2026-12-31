module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack76At76 : Lite.pack wires 76 1 = true := by decide +kernel

theorem pack76 : Lite.pack wires 76 1 = true :=
  pack76At76

#print axioms pack76
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
