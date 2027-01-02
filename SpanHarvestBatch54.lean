module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack54At54 : Lite.pack wires 54 1 = true := by decide +kernel
theorem pack54At55 : Lite.pack wires 55 1 = true := by decide +kernel
theorem pack54At56 : Lite.pack wires 56 1 = true := by decide +kernel

theorem pack54 : Lite.pack wires 54 3 = true :=
  (Ladder.pair (f:=wires) (a:=54) (b:=55) (n:=1) (m:=2) rfl pack54At54 (Ladder.pair (f:=wires) (a:=55) (b:=56) (n:=1) (m:=1) rfl pack54At55 pack54At56))

#print axioms pack54
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
