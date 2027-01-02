module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack26At26 : Lite.pack wires 26 1 = true := by decide +kernel
theorem pack26At27 : Lite.pack wires 27 1 = true := by decide +kernel
theorem pack26At28 : Lite.pack wires 28 1 = true := by decide +kernel

theorem pack26 : Lite.pack wires 26 3 = true :=
  (Ladder.pair (f:=wires) (a:=26) (b:=27) (n:=1) (m:=2) rfl pack26At26 (Ladder.pair (f:=wires) (a:=27) (b:=28) (n:=1) (m:=1) rfl pack26At27 pack26At28))

#print axioms pack26
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
