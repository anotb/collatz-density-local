module
public import D37DeltaBloomSet05Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q05Page4200At5887 : Lite.pack q05.test 5887 18 = true := by decide +kernel
theorem q05Page4200At5905 : Lite.pack q05.test 5905 18 = true := by decide +kernel
theorem q05Page4200At5923 : Lite.pack q05.test 5923 18 = true := by decide +kernel
theorem q05Page4200At5941 : Lite.pack q05.test 5941 17 = true := by decide +kernel

theorem q05Page4200 : Lite.pack q05.test 5887 71 = true :=
  (Ladder.pair (f:=q05.test) (a:=5887) (b:=5923) (n:=36) (m:=35) rfl (Ladder.pair (f:=q05.test) (a:=5887) (b:=5905) (n:=18) (m:=18) rfl q05Page4200At5887 q05Page4200At5905) (Ladder.pair (f:=q05.test) (a:=5923) (b:=5941) (n:=18) (m:=17) rfl q05Page4200At5923 q05Page4200At5941))

#print axioms q05Page4200

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
