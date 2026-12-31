module
public import D37DeltaBloomSet06Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q06Page4200At5874 : Lite.pack q06.test 5874 18 = true := by decide +kernel
theorem q06Page4200At5892 : Lite.pack q06.test 5892 18 = true := by decide +kernel
theorem q06Page4200At5910 : Lite.pack q06.test 5910 18 = true := by decide +kernel
theorem q06Page4200At5928 : Lite.pack q06.test 5928 18 = true := by decide +kernel
theorem q06Page4200At5946 : Lite.pack q06.test 5946 18 = true := by decide +kernel
theorem q06Page4200At5964 : Lite.pack q06.test 5964 18 = true := by decide +kernel
theorem q06Page4200At5982 : Lite.pack q06.test 5982 18 = true := by decide +kernel
theorem q06Page4200At6000 : Lite.pack q06.test 6000 18 = true := by decide +kernel
theorem q06Page4200At6018 : Lite.pack q06.test 6018 18 = true := by decide +kernel
theorem q06Page4200At6036 : Lite.pack q06.test 6036 18 = true := by decide +kernel
theorem q06Page4200At6054 : Lite.pack q06.test 6054 18 = true := by decide +kernel
theorem q06Page4200At6072 : Lite.pack q06.test 6072 18 = true := by decide +kernel
theorem q06Page4200At6090 : Lite.pack q06.test 6090 18 = true := by decide +kernel
theorem q06Page4200At6108 : Lite.pack q06.test 6108 18 = true := by decide +kernel
theorem q06Page4200At6126 : Lite.pack q06.test 6126 18 = true := by decide +kernel
theorem q06Page4200At6144 : Lite.pack q06.test 6144 18 = true := by decide +kernel
theorem q06Page4200At6162 : Lite.pack q06.test 6162 18 = true := by decide +kernel
theorem q06Page4200At6180 : Lite.pack q06.test 6180 18 = true := by decide +kernel
theorem q06Page4200At6198 : Lite.pack q06.test 6198 18 = true := by decide +kernel
theorem q06Page4200At6216 : Lite.pack q06.test 6216 18 = true := by decide +kernel
theorem q06Page4200At6234 : Lite.pack q06.test 6234 18 = true := by decide +kernel
theorem q06Page4200At6252 : Lite.pack q06.test 6252 5 = true := by decide +kernel

theorem q06Page4200 : Lite.pack q06.test 5874 383 = true :=
  (Ladder.pair (f:=q06.test) (a:=5874) (b:=6162) (n:=288) (m:=95) rfl (Ladder.pair (f:=q06.test) (a:=5874) (b:=6018) (n:=144) (m:=144) rfl (Ladder.pair (f:=q06.test) (a:=5874) (b:=5946) (n:=72) (m:=72) rfl (Ladder.pair (f:=q06.test) (a:=5874) (b:=5910) (n:=36) (m:=36) rfl (Ladder.pair (f:=q06.test) (a:=5874) (b:=5892) (n:=18) (m:=18) rfl q06Page4200At5874 q06Page4200At5892) (Ladder.pair (f:=q06.test) (a:=5910) (b:=5928) (n:=18) (m:=18) rfl q06Page4200At5910 q06Page4200At5928)) (Ladder.pair (f:=q06.test) (a:=5946) (b:=5982) (n:=36) (m:=36) rfl (Ladder.pair (f:=q06.test) (a:=5946) (b:=5964) (n:=18) (m:=18) rfl q06Page4200At5946 q06Page4200At5964) (Ladder.pair (f:=q06.test) (a:=5982) (b:=6000) (n:=18) (m:=18) rfl q06Page4200At5982 q06Page4200At6000))) (Ladder.pair (f:=q06.test) (a:=6018) (b:=6090) (n:=72) (m:=72) rfl (Ladder.pair (f:=q06.test) (a:=6018) (b:=6054) (n:=36) (m:=36) rfl (Ladder.pair (f:=q06.test) (a:=6018) (b:=6036) (n:=18) (m:=18) rfl q06Page4200At6018 q06Page4200At6036) (Ladder.pair (f:=q06.test) (a:=6054) (b:=6072) (n:=18) (m:=18) rfl q06Page4200At6054 q06Page4200At6072)) (Ladder.pair (f:=q06.test) (a:=6090) (b:=6126) (n:=36) (m:=36) rfl (Ladder.pair (f:=q06.test) (a:=6090) (b:=6108) (n:=18) (m:=18) rfl q06Page4200At6090 q06Page4200At6108) (Ladder.pair (f:=q06.test) (a:=6126) (b:=6144) (n:=18) (m:=18) rfl q06Page4200At6126 q06Page4200At6144)))) (Ladder.pair (f:=q06.test) (a:=6162) (b:=6234) (n:=72) (m:=23) rfl (Ladder.pair (f:=q06.test) (a:=6162) (b:=6198) (n:=36) (m:=36) rfl (Ladder.pair (f:=q06.test) (a:=6162) (b:=6180) (n:=18) (m:=18) rfl q06Page4200At6162 q06Page4200At6180) (Ladder.pair (f:=q06.test) (a:=6198) (b:=6216) (n:=18) (m:=18) rfl q06Page4200At6198 q06Page4200At6216)) (Ladder.pair (f:=q06.test) (a:=6234) (b:=6252) (n:=18) (m:=5) rfl q06Page4200At6234 q06Page4200At6252)))

#print axioms q06Page4200

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
