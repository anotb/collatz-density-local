module
public import SpanHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack0At0 : Lite.pack wires 0 1 = true := by decide +kernel
theorem pack0At1 : Lite.pack wires 1 1 = true := by decide +kernel
theorem pack0At2 : Lite.pack wires 2 1 = true := by decide +kernel
theorem pack0At3 : Lite.pack wires 3 1 = true := by decide +kernel
theorem pack0At4 : Lite.pack wires 4 1 = true := by decide +kernel
theorem pack0At5 : Lite.pack wires 5 1 = true := by decide +kernel

theorem pack0 : Lite.pack wires 0 6 = true :=
  (Ladder.pair (f:=wires) (a:=0) (b:=3) (n:=3) (m:=3) rfl (Ladder.pair (f:=wires) (a:=0) (b:=1) (n:=1) (m:=2) rfl pack0At0 (Ladder.pair (f:=wires) (a:=1) (b:=2) (n:=1) (m:=1) rfl pack0At1 pack0At2)) (Ladder.pair (f:=wires) (a:=3) (b:=4) (n:=1) (m:=2) rfl pack0At3 (Ladder.pair (f:=wires) (a:=4) (b:=5) (n:=1) (m:=1) rfl pack0At4 pack0At5)))

#print axioms pack0
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
