module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack72At72 : Lite.pack wires 72 1 = true := by decide +kernel

theorem pack72 : Lite.pack wires 72 1 = true :=
  pack72At72

#print axioms pack72
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
