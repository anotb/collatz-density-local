module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack11At11 : Lite.pack wires 11 1 = true := by decide +kernel
theorem pack11At12 : Lite.pack wires 12 1 = true := by decide +kernel
theorem pack11At13 : Lite.pack wires 13 1 = true := by decide +kernel

theorem pack11 : Lite.pack wires 11 3 = true :=
  (Ladder.pair (f:=wires) (a:=11) (b:=12) (n:=1) (m:=2) rfl pack11At11 (Ladder.pair (f:=wires) (a:=12) (b:=13) (n:=1) (m:=1) rfl pack11At12 pack11At13))

#print axioms pack11
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
