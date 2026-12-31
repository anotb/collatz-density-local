module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack77At77 : Lite.pack wires 77 1 = true := by decide +kernel

theorem pack77 : Lite.pack wires 77 1 = true :=
  pack77At77

#print axioms pack77
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
