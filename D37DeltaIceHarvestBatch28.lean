module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack28At28 : Lite.pack wires 28 1 = true := by decide +kernel

theorem pack28 : Lite.pack wires 28 1 = true :=
  pack28At28

#print axioms pack28
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
