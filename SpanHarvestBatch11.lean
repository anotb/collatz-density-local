module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack11At11 : Lite.pack wires 11 1 = true := by decide +kernel
theorem pack11At12 : Lite.pack wires 12 1 = true := by decide +kernel
theorem pack11At13 : Lite.pack wires 13 1 = true := by decide +kernel
theorem pack11At14 : Lite.pack wires 14 1 = true := by decide +kernel

theorem pack11 : Lite.pack wires 11 4 = true :=
  (Ladder.pair (f:=wires) (a:=11) (b:=13) (n:=2) (m:=2) rfl (Ladder.pair (f:=wires) (a:=11) (b:=12) (n:=1) (m:=1) rfl pack11At11 pack11At12) (Ladder.pair (f:=wires) (a:=13) (b:=14) (n:=1) (m:=1) rfl pack11At13 pack11At14))

#print axioms pack11
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
