module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack17At17 : Lite.pack wires 17 1 = true := by decide +kernel
theorem pack17At18 : Lite.pack wires 18 1 = true := by decide +kernel

theorem pack17 : Lite.pack wires 17 2 = true :=
  (Ladder.pair (f:=wires) (a:=17) (b:=18) (n:=1) (m:=1) rfl pack17At17 pack17At18)

#print axioms pack17
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
