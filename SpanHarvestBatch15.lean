module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack15At15 : Lite.pack wires 15 1 = true := by decide +kernel
theorem pack15At16 : Lite.pack wires 16 1 = true := by decide +kernel

theorem pack15 : Lite.pack wires 15 2 = true :=
  (Ladder.pair (f:=wires) (a:=15) (b:=16) (n:=1) (m:=1) rfl pack15At15 pack15At16)

#print axioms pack15
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
