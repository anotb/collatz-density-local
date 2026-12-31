module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack30At30 : Lite.pack wires 30 1 = true := by decide +kernel
theorem pack30At31 : Lite.pack wires 31 1 = true := by decide +kernel
theorem pack30At32 : Lite.pack wires 32 1 = true := by decide +kernel

theorem pack30 : Lite.pack wires 30 3 = true :=
  (Ladder.pair (f:=wires) (a:=30) (b:=31) (n:=1) (m:=2) rfl pack30At30 (Ladder.pair (f:=wires) (a:=31) (b:=32) (n:=1) (m:=1) rfl pack30At31 pack30At32))

#print axioms pack30
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
