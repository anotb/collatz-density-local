module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack40At40 : Lite.pack wires 40 1 = true := by decide +kernel
theorem pack40At41 : Lite.pack wires 41 1 = true := by decide +kernel
theorem pack40At42 : Lite.pack wires 42 1 = true := by decide +kernel

theorem pack40 : Lite.pack wires 40 3 = true :=
  (Ladder.pair (f:=wires) (a:=40) (b:=41) (n:=1) (m:=2) rfl pack40At40 (Ladder.pair (f:=wires) (a:=41) (b:=42) (n:=1) (m:=1) rfl pack40At41 pack40At42))

#print axioms pack40
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
