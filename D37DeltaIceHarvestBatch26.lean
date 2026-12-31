module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack26At26 : Lite.pack wires 26 1 = true := by decide +kernel

theorem pack26 : Lite.pack wires 26 1 = true :=
  pack26At26

#print axioms pack26
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
