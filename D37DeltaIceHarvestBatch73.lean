module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack73At73 : Lite.pack wires 73 1 = true := by decide +kernel

theorem pack73 : Lite.pack wires 73 1 = true :=
  pack73At73

#print axioms pack73
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
