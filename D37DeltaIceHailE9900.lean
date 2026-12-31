module
public import D37DeltaIceHailL18

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hail
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E9900CoreAt11527 : Lite.pack L18Row 11527 10 = true := by decide +kernel
theorem E9900CoreAt11537 : Lite.pack L18Row 11537 10 = true := by decide +kernel
theorem E9900CoreAt11547 : Lite.pack L18Row 11547 10 = true := by decide +kernel
theorem E9900CoreAt11557 : Lite.pack L18Row 11557 8 = true := by decide +kernel

theorem E9900Core : Lite.pack L18Row 11527 38 = true :=
  (Ladder.pair (f:=L18Row) (a:=11527) (b:=11547) (n:=20) (m:=18) rfl (Ladder.pair (f:=L18Row) (a:=11527) (b:=11537) (n:=10) (m:=10) rfl E9900CoreAt11527 E9900CoreAt11537) (Ladder.pair (f:=L18Row) (a:=11547) (b:=11557) (n:=10) (m:=8) rfl E9900CoreAt11547 E9900CoreAt11557))

#print axioms E9900Core
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
