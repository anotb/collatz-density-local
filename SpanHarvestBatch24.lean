module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack24At24 : Lite.pack wires 24 1 = true := by decide +kernel
theorem pack24At25 : Lite.pack wires 25 1 = true := by decide +kernel

theorem pack24 : Lite.pack wires 24 2 = true :=
  (Ladder.pair (f:=wires) (a:=24) (b:=25) (n:=1) (m:=1) rfl pack24At24 pack24At25)

#print axioms pack24
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
