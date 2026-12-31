module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack64At64 : Lite.pack wires 64 1 = true := by decide +kernel
theorem pack64At65 : Lite.pack wires 65 1 = true := by decide +kernel
theorem pack64At66 : Lite.pack wires 66 1 = true := by decide +kernel

theorem pack64 : Lite.pack wires 64 3 = true :=
  (Ladder.pair (f:=wires) (a:=64) (b:=65) (n:=1) (m:=2) rfl pack64At64 (Ladder.pair (f:=wires) (a:=65) (b:=66) (n:=1) (m:=1) rfl pack64At65 pack64At66))

#print axioms pack64
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
