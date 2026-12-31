module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack41At41 : Lite.pack wires 41 1 = true := by decide +kernel

theorem pack41 : Lite.pack wires 41 1 = true :=
  pack41At41

#print axioms pack41
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
