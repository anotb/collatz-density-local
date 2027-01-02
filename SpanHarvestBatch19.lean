module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack19At19 : Lite.pack wires 19 1 = true := by decide +kernel
theorem pack19At20 : Lite.pack wires 20 1 = true := by decide +kernel
theorem pack19At21 : Lite.pack wires 21 1 = true := by decide +kernel

theorem pack19 : Lite.pack wires 19 3 = true :=
  (Ladder.pair (f:=wires) (a:=19) (b:=20) (n:=1) (m:=2) rfl pack19At19 (Ladder.pair (f:=wires) (a:=20) (b:=21) (n:=1) (m:=1) rfl pack19At20 pack19At21))

#print axioms pack19
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
