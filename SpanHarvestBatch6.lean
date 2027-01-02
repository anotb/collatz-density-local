module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack6At6 : Lite.pack wires 6 1 = true := by decide +kernel
theorem pack6At7 : Lite.pack wires 7 1 = true := by decide +kernel
theorem pack6At8 : Lite.pack wires 8 1 = true := by decide +kernel

theorem pack6 : Lite.pack wires 6 3 = true :=
  (Ladder.pair (f:=wires) (a:=6) (b:=7) (n:=1) (m:=2) rfl pack6At6 (Ladder.pair (f:=wires) (a:=7) (b:=8) (n:=1) (m:=1) rfl pack6At7 pack6At8))

#print axioms pack6
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
