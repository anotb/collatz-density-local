module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack39At39 : Lite.pack wires 39 1 = true := by decide +kernel

theorem pack39 : Lite.pack wires 39 1 = true :=
  pack39At39

#print axioms pack39
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
