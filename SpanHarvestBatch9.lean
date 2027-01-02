module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack9At9 : Lite.pack wires 9 1 = true := by decide +kernel
theorem pack9At10 : Lite.pack wires 10 1 = true := by decide +kernel

theorem pack9 : Lite.pack wires 9 2 = true :=
  (Ladder.pair (f:=wires) (a:=9) (b:=10) (n:=1) (m:=1) rfl pack9At9 pack9At10)

#print axioms pack9
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
