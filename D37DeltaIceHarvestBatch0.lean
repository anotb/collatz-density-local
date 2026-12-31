module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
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
theorem pack0At6 : Lite.pack wires 6 1 = true := by decide +kernel

theorem pack0 : Lite.pack wires 0 7 = true :=
  (Ladder.pair (f:=wires) (a:=0) (b:=3) (n:=3) (m:=4) rfl (Ladder.pair (f:=wires) (a:=0) (b:=1) (n:=1) (m:=2) rfl pack0At0 (Ladder.pair (f:=wires) (a:=1) (b:=2) (n:=1) (m:=1) rfl pack0At1 pack0At2)) (Ladder.pair (f:=wires) (a:=3) (b:=5) (n:=2) (m:=2) rfl (Ladder.pair (f:=wires) (a:=3) (b:=4) (n:=1) (m:=1) rfl pack0At3 pack0At4) (Ladder.pair (f:=wires) (a:=5) (b:=6) (n:=1) (m:=1) rfl pack0At5 pack0At6)))

#print axioms pack0
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
