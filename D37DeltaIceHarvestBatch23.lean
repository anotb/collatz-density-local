module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack23At23 : Lite.pack wires 23 1 = true := by decide +kernel

theorem pack23 : Lite.pack wires 23 1 = true :=
  pack23At23

#print axioms pack23
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
