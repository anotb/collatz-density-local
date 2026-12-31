module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack21At21 : Lite.pack wires 21 1 = true := by decide +kernel
theorem pack21At22 : Lite.pack wires 22 1 = true := by decide +kernel

theorem pack21 : Lite.pack wires 21 2 = true :=
  (Ladder.pair (f:=wires) (a:=21) (b:=22) (n:=1) (m:=1) rfl pack21At21 pack21At22)

#print axioms pack21
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
