module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack38At38 : Lite.pack wires 38 1 = true := by decide +kernel
theorem pack38At39 : Lite.pack wires 39 1 = true := by decide +kernel

theorem pack38 : Lite.pack wires 38 2 = true :=
  (Ladder.pair (f:=wires) (a:=38) (b:=39) (n:=1) (m:=1) rfl pack38At38 pack38At39)

#print axioms pack38
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
