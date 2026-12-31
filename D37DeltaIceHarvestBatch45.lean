module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack45At45 : Lite.pack wires 45 1 = true := by decide +kernel
theorem pack45At46 : Lite.pack wires 46 1 = true := by decide +kernel
theorem pack45At47 : Lite.pack wires 47 1 = true := by decide +kernel

theorem pack45 : Lite.pack wires 45 3 = true :=
  (Ladder.pair (f:=wires) (a:=45) (b:=46) (n:=1) (m:=2) rfl pack45At45 (Ladder.pair (f:=wires) (a:=46) (b:=47) (n:=1) (m:=1) rfl pack45At46 pack45At47))

#print axioms pack45
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
