module
public import D37DeltaIceHarvestShapes

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem pack7At7 : Lite.pack wires 7 1 = true := by decide +kernel
theorem pack7At8 : Lite.pack wires 8 1 = true := by decide +kernel
theorem pack7At9 : Lite.pack wires 9 1 = true := by decide +kernel
theorem pack7At10 : Lite.pack wires 10 1 = true := by decide +kernel

theorem pack7 : Lite.pack wires 7 4 = true :=
  (Ladder.pair (f:=wires) (a:=7) (b:=9) (n:=2) (m:=2) rfl (Ladder.pair (f:=wires) (a:=7) (b:=8) (n:=1) (m:=1) rfl pack7At7 pack7At8) (Ladder.pair (f:=wires) (a:=9) (b:=10) (n:=1) (m:=1) rfl pack7At9 pack7At10))

#print axioms pack7
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
