module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack74At74 : Lite.pack wires 74 1 = true := by decide +kernel

theorem pack74 : Lite.pack wires 74 1 = true :=
  pack74At74

#print axioms pack74
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
