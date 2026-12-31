module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack42At42 : Lite.pack wires 42 1 = true := by decide +kernel

theorem pack42 : Lite.pack wires 42 1 = true :=
  pack42At42

#print axioms pack42
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
