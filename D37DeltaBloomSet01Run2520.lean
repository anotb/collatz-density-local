module
public import D37DeltaBloomSet01Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q01Page2520At4177 : Lite.pack q01.test 4177 18 = true := by decide +kernel
theorem q01Page2520At4195 : Lite.pack q01.test 4195 18 = true := by decide +kernel
theorem q01Page2520At4213 : Lite.pack q01.test 4213 18 = true := by decide +kernel
theorem q01Page2520At4231 : Lite.pack q01.test 4231 18 = true := by decide +kernel
theorem q01Page2520At4249 : Lite.pack q01.test 4249 18 = true := by decide +kernel
theorem q01Page2520At4267 : Lite.pack q01.test 4267 18 = true := by decide +kernel
theorem q01Page2520At4285 : Lite.pack q01.test 4285 18 = true := by decide +kernel
theorem q01Page2520At4303 : Lite.pack q01.test 4303 18 = true := by decide +kernel
theorem q01Page2520At4321 : Lite.pack q01.test 4321 18 = true := by decide +kernel
theorem q01Page2520At4339 : Lite.pack q01.test 4339 18 = true := by decide +kernel
theorem q01Page2520At4357 : Lite.pack q01.test 4357 18 = true := by decide +kernel
theorem q01Page2520At4375 : Lite.pack q01.test 4375 18 = true := by decide +kernel
theorem q01Page2520At4393 : Lite.pack q01.test 4393 18 = true := by decide +kernel
theorem q01Page2520At4411 : Lite.pack q01.test 4411 18 = true := by decide +kernel
theorem q01Page2520At4429 : Lite.pack q01.test 4429 18 = true := by decide +kernel
theorem q01Page2520At4447 : Lite.pack q01.test 4447 18 = true := by decide +kernel
theorem q01Page2520At4465 : Lite.pack q01.test 4465 18 = true := by decide +kernel
theorem q01Page2520At4483 : Lite.pack q01.test 4483 18 = true := by decide +kernel
theorem q01Page2520At4501 : Lite.pack q01.test 4501 18 = true := by decide +kernel
theorem q01Page2520At4519 : Lite.pack q01.test 4519 18 = true := by decide +kernel
theorem q01Page2520At4537 : Lite.pack q01.test 4537 18 = true := by decide +kernel
theorem q01Page2520At4555 : Lite.pack q01.test 4555 18 = true := by decide +kernel
theorem q01Page2520At4573 : Lite.pack q01.test 4573 18 = true := by decide +kernel
theorem q01Page2520At4591 : Lite.pack q01.test 4591 12 = true := by decide +kernel

theorem q01Page2520 : Lite.pack q01.test 4177 426 = true :=
  (Ladder.pair (f:=q01.test) (a:=4177) (b:=4465) (n:=288) (m:=138) rfl (Ladder.pair (f:=q01.test) (a:=4177) (b:=4321) (n:=144) (m:=144) rfl (Ladder.pair (f:=q01.test) (a:=4177) (b:=4249) (n:=72) (m:=72) rfl (Ladder.pair (f:=q01.test) (a:=4177) (b:=4213) (n:=36) (m:=36) rfl (Ladder.pair (f:=q01.test) (a:=4177) (b:=4195) (n:=18) (m:=18) rfl q01Page2520At4177 q01Page2520At4195) (Ladder.pair (f:=q01.test) (a:=4213) (b:=4231) (n:=18) (m:=18) rfl q01Page2520At4213 q01Page2520At4231)) (Ladder.pair (f:=q01.test) (a:=4249) (b:=4285) (n:=36) (m:=36) rfl (Ladder.pair (f:=q01.test) (a:=4249) (b:=4267) (n:=18) (m:=18) rfl q01Page2520At4249 q01Page2520At4267) (Ladder.pair (f:=q01.test) (a:=4285) (b:=4303) (n:=18) (m:=18) rfl q01Page2520At4285 q01Page2520At4303))) (Ladder.pair (f:=q01.test) (a:=4321) (b:=4393) (n:=72) (m:=72) rfl (Ladder.pair (f:=q01.test) (a:=4321) (b:=4357) (n:=36) (m:=36) rfl (Ladder.pair (f:=q01.test) (a:=4321) (b:=4339) (n:=18) (m:=18) rfl q01Page2520At4321 q01Page2520At4339) (Ladder.pair (f:=q01.test) (a:=4357) (b:=4375) (n:=18) (m:=18) rfl q01Page2520At4357 q01Page2520At4375)) (Ladder.pair (f:=q01.test) (a:=4393) (b:=4429) (n:=36) (m:=36) rfl (Ladder.pair (f:=q01.test) (a:=4393) (b:=4411) (n:=18) (m:=18) rfl q01Page2520At4393 q01Page2520At4411) (Ladder.pair (f:=q01.test) (a:=4429) (b:=4447) (n:=18) (m:=18) rfl q01Page2520At4429 q01Page2520At4447)))) (Ladder.pair (f:=q01.test) (a:=4465) (b:=4537) (n:=72) (m:=66) rfl (Ladder.pair (f:=q01.test) (a:=4465) (b:=4501) (n:=36) (m:=36) rfl (Ladder.pair (f:=q01.test) (a:=4465) (b:=4483) (n:=18) (m:=18) rfl q01Page2520At4465 q01Page2520At4483) (Ladder.pair (f:=q01.test) (a:=4501) (b:=4519) (n:=18) (m:=18) rfl q01Page2520At4501 q01Page2520At4519)) (Ladder.pair (f:=q01.test) (a:=4537) (b:=4573) (n:=36) (m:=30) rfl (Ladder.pair (f:=q01.test) (a:=4537) (b:=4555) (n:=18) (m:=18) rfl q01Page2520At4537 q01Page2520At4555) (Ladder.pair (f:=q01.test) (a:=4573) (b:=4591) (n:=18) (m:=12) rfl q01Page2520At4573 q01Page2520At4591))))

#print axioms q01Page2520

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
