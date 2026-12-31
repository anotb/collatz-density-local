module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack78At78 : Lite.pack wires 78 1 = true := by decide +kernel

theorem pack78 : Lite.pack wires 78 1 = true :=
  pack78At78

#print axioms pack78
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
