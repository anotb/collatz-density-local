module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack27At27 : Lite.pack wires 27 1 = true := by decide +kernel

theorem pack27 : Lite.pack wires 27 1 = true :=
  pack27At27

#print axioms pack27
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
