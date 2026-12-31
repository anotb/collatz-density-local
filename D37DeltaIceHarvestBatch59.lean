module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack59At59 : Lite.pack wires 59 1 = true := by decide +kernel

theorem pack59 : Lite.pack wires 59 1 = true :=
  pack59At59

#print axioms pack59
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
