module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack14At14 : Lite.pack wires 14 1 = true := by decide +kernel
theorem pack14At15 : Lite.pack wires 15 1 = true := by decide +kernel
theorem pack14At16 : Lite.pack wires 16 1 = true := by decide +kernel

theorem pack14 : Lite.pack wires 14 3 = true :=
  (Ladder.pair (f:=wires) (a:=14) (b:=15) (n:=1) (m:=2) rfl pack14At14 (Ladder.pair (f:=wires) (a:=15) (b:=16) (n:=1) (m:=1) rfl pack14At15 pack14At16))

#print axioms pack14
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
