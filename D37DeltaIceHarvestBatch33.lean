module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack33At33 : Lite.pack wires 33 1 = true := by decide +kernel
theorem pack33At34 : Lite.pack wires 34 1 = true := by decide +kernel
theorem pack33At35 : Lite.pack wires 35 1 = true := by decide +kernel

theorem pack33 : Lite.pack wires 33 3 = true :=
  (Ladder.pair (f:=wires) (a:=33) (b:=34) (n:=1) (m:=2) rfl pack33At33 (Ladder.pair (f:=wires) (a:=34) (b:=35) (n:=1) (m:=1) rfl pack33At34 pack33At35))

#print axioms pack33
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
