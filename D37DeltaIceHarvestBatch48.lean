module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack48At48 : Lite.pack wires 48 1 = true := by decide +kernel
theorem pack48At49 : Lite.pack wires 49 1 = true := by decide +kernel
theorem pack48At50 : Lite.pack wires 50 1 = true := by decide +kernel
theorem pack48At51 : Lite.pack wires 51 1 = true := by decide +kernel

theorem pack48 : Lite.pack wires 48 4 = true :=
  (Ladder.pair (f:=wires) (a:=48) (b:=50) (n:=2) (m:=2) rfl (Ladder.pair (f:=wires) (a:=48) (b:=49) (n:=1) (m:=1) rfl pack48At48 pack48At49) (Ladder.pair (f:=wires) (a:=50) (b:=51) (n:=1) (m:=1) rfl pack48At50 pack48At51))

#print axioms pack48
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
