module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E2520CoreAt4121 : Lite.pack row 4121 8 = true := by decide +kernel
theorem E2520CoreAt4129 : Lite.pack row 4129 8 = true := by decide +kernel
theorem E2520CoreAt4137 : Lite.pack row 4137 8 = true := by decide +kernel
theorem E2520CoreAt4145 : Lite.pack row 4145 8 = true := by decide +kernel
theorem E2520CoreAt4153 : Lite.pack row 4153 8 = true := by decide +kernel
theorem E2520CoreAt4161 : Lite.pack row 4161 8 = true := by decide +kernel
theorem E2520CoreAt4169 : Lite.pack row 4169 8 = true := by decide +kernel
theorem E2520CoreAt4177 : Lite.pack row 4177 8 = true := by decide +kernel
theorem E2520CoreAt4185 : Lite.pack row 4185 8 = true := by decide +kernel
theorem E2520CoreAt4193 : Lite.pack row 4193 8 = true := by decide +kernel
theorem E2520CoreAt4201 : Lite.pack row 4201 8 = true := by decide +kernel
theorem E2520CoreAt4209 : Lite.pack row 4209 8 = true := by decide +kernel
theorem E2520CoreAt4217 : Lite.pack row 4217 8 = true := by decide +kernel
theorem E2520CoreAt4225 : Lite.pack row 4225 8 = true := by decide +kernel
theorem E2520CoreAt4233 : Lite.pack row 4233 8 = true := by decide +kernel
theorem E2520CoreAt4241 : Lite.pack row 4241 8 = true := by decide +kernel
theorem E2520CoreAt4249 : Lite.pack row 4249 8 = true := by decide +kernel
theorem E2520CoreAt4257 : Lite.pack row 4257 8 = true := by decide +kernel
theorem E2520CoreAt4265 : Lite.pack row 4265 8 = true := by decide +kernel
theorem E2520CoreAt4273 : Lite.pack row 4273 8 = true := by decide +kernel
theorem E2520CoreAt4281 : Lite.pack row 4281 8 = true := by decide +kernel
theorem E2520CoreAt4289 : Lite.pack row 4289 8 = true := by decide +kernel
theorem E2520CoreAt4297 : Lite.pack row 4297 8 = true := by decide +kernel
theorem E2520CoreAt4305 : Lite.pack row 4305 8 = true := by decide +kernel
theorem E2520CoreAt4313 : Lite.pack row 4313 8 = true := by decide +kernel
theorem E2520CoreAt4321 : Lite.pack row 4321 8 = true := by decide +kernel
theorem E2520CoreAt4329 : Lite.pack row 4329 8 = true := by decide +kernel
theorem E2520CoreAt4337 : Lite.pack row 4337 8 = true := by decide +kernel
theorem E2520CoreAt4345 : Lite.pack row 4345 8 = true := by decide +kernel
theorem E2520CoreAt4353 : Lite.pack row 4353 8 = true := by decide +kernel
theorem E2520CoreAt4361 : Lite.pack row 4361 8 = true := by decide +kernel
theorem E2520CoreAt4369 : Lite.pack row 4369 8 = true := by decide +kernel
theorem E2520CoreAt4377 : Lite.pack row 4377 8 = true := by decide +kernel
theorem E2520CoreAt4385 : Lite.pack row 4385 8 = true := by decide +kernel
theorem E2520CoreAt4393 : Lite.pack row 4393 8 = true := by decide +kernel
theorem E2520CoreAt4401 : Lite.pack row 4401 8 = true := by decide +kernel
theorem E2520CoreAt4409 : Lite.pack row 4409 8 = true := by decide +kernel
theorem E2520CoreAt4417 : Lite.pack row 4417 8 = true := by decide +kernel
theorem E2520CoreAt4425 : Lite.pack row 4425 8 = true := by decide +kernel
theorem E2520CoreAt4433 : Lite.pack row 4433 8 = true := by decide +kernel
theorem E2520CoreAt4441 : Lite.pack row 4441 8 = true := by decide +kernel
theorem E2520CoreAt4449 : Lite.pack row 4449 8 = true := by decide +kernel
theorem E2520CoreAt4457 : Lite.pack row 4457 8 = true := by decide +kernel
theorem E2520CoreAt4465 : Lite.pack row 4465 8 = true := by decide +kernel
theorem E2520CoreAt4473 : Lite.pack row 4473 8 = true := by decide +kernel
theorem E2520CoreAt4481 : Lite.pack row 4481 8 = true := by decide +kernel
theorem E2520CoreAt4489 : Lite.pack row 4489 8 = true := by decide +kernel
theorem E2520CoreAt4497 : Lite.pack row 4497 8 = true := by decide +kernel
theorem E2520CoreAt4505 : Lite.pack row 4505 8 = true := by decide +kernel
theorem E2520CoreAt4513 : Lite.pack row 4513 8 = true := by decide +kernel
theorem E2520CoreAt4521 : Lite.pack row 4521 8 = true := by decide +kernel
theorem E2520CoreAt4529 : Lite.pack row 4529 8 = true := by decide +kernel
theorem E2520CoreAt4537 : Lite.pack row 4537 4 = true := by decide +kernel

theorem E2520Core : Lite.pack row 4121 420 = true :=
  (Ladder.pair (f:=row) (a:=4121) (b:=4329) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=4121) (b:=4225) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=4121) (b:=4169) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=4121) (b:=4145) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=4121) (b:=4129) (n:=8) (m:=16) rfl E2520CoreAt4121 (Ladder.pair (f:=row) (a:=4129) (b:=4137) (n:=8) (m:=8) rfl E2520CoreAt4129 E2520CoreAt4137)) (Ladder.pair (f:=row) (a:=4145) (b:=4153) (n:=8) (m:=16) rfl E2520CoreAt4145 (Ladder.pair (f:=row) (a:=4153) (b:=4161) (n:=8) (m:=8) rfl E2520CoreAt4153 E2520CoreAt4161))) (Ladder.pair (f:=row) (a:=4169) (b:=4193) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4169) (b:=4177) (n:=8) (m:=16) rfl E2520CoreAt4169 (Ladder.pair (f:=row) (a:=4177) (b:=4185) (n:=8) (m:=8) rfl E2520CoreAt4177 E2520CoreAt4185)) (Ladder.pair (f:=row) (a:=4193) (b:=4209) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4193) (b:=4201) (n:=8) (m:=8) rfl E2520CoreAt4193 E2520CoreAt4201) (Ladder.pair (f:=row) (a:=4209) (b:=4217) (n:=8) (m:=8) rfl E2520CoreAt4209 E2520CoreAt4217)))) (Ladder.pair (f:=row) (a:=4225) (b:=4273) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=4225) (b:=4249) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=4225) (b:=4233) (n:=8) (m:=16) rfl E2520CoreAt4225 (Ladder.pair (f:=row) (a:=4233) (b:=4241) (n:=8) (m:=8) rfl E2520CoreAt4233 E2520CoreAt4241)) (Ladder.pair (f:=row) (a:=4249) (b:=4257) (n:=8) (m:=16) rfl E2520CoreAt4249 (Ladder.pair (f:=row) (a:=4257) (b:=4265) (n:=8) (m:=8) rfl E2520CoreAt4257 E2520CoreAt4265))) (Ladder.pair (f:=row) (a:=4273) (b:=4297) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4273) (b:=4281) (n:=8) (m:=16) rfl E2520CoreAt4273 (Ladder.pair (f:=row) (a:=4281) (b:=4289) (n:=8) (m:=8) rfl E2520CoreAt4281 E2520CoreAt4289)) (Ladder.pair (f:=row) (a:=4297) (b:=4313) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4297) (b:=4305) (n:=8) (m:=8) rfl E2520CoreAt4297 E2520CoreAt4305) (Ladder.pair (f:=row) (a:=4313) (b:=4321) (n:=8) (m:=8) rfl E2520CoreAt4313 E2520CoreAt4321))))) (Ladder.pair (f:=row) (a:=4329) (b:=4433) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=4329) (b:=4377) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=4329) (b:=4353) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=4329) (b:=4337) (n:=8) (m:=16) rfl E2520CoreAt4329 (Ladder.pair (f:=row) (a:=4337) (b:=4345) (n:=8) (m:=8) rfl E2520CoreAt4337 E2520CoreAt4345)) (Ladder.pair (f:=row) (a:=4353) (b:=4361) (n:=8) (m:=16) rfl E2520CoreAt4353 (Ladder.pair (f:=row) (a:=4361) (b:=4369) (n:=8) (m:=8) rfl E2520CoreAt4361 E2520CoreAt4369))) (Ladder.pair (f:=row) (a:=4377) (b:=4401) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4377) (b:=4385) (n:=8) (m:=16) rfl E2520CoreAt4377 (Ladder.pair (f:=row) (a:=4385) (b:=4393) (n:=8) (m:=8) rfl E2520CoreAt4385 E2520CoreAt4393)) (Ladder.pair (f:=row) (a:=4401) (b:=4417) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4401) (b:=4409) (n:=8) (m:=8) rfl E2520CoreAt4401 E2520CoreAt4409) (Ladder.pair (f:=row) (a:=4417) (b:=4425) (n:=8) (m:=8) rfl E2520CoreAt4417 E2520CoreAt4425)))) (Ladder.pair (f:=row) (a:=4433) (b:=4489) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=4433) (b:=4457) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4433) (b:=4441) (n:=8) (m:=16) rfl E2520CoreAt4433 (Ladder.pair (f:=row) (a:=4441) (b:=4449) (n:=8) (m:=8) rfl E2520CoreAt4441 E2520CoreAt4449)) (Ladder.pair (f:=row) (a:=4457) (b:=4473) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4457) (b:=4465) (n:=8) (m:=8) rfl E2520CoreAt4457 E2520CoreAt4465) (Ladder.pair (f:=row) (a:=4473) (b:=4481) (n:=8) (m:=8) rfl E2520CoreAt4473 E2520CoreAt4481))) (Ladder.pair (f:=row) (a:=4489) (b:=4513) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=4489) (b:=4497) (n:=8) (m:=16) rfl E2520CoreAt4489 (Ladder.pair (f:=row) (a:=4497) (b:=4505) (n:=8) (m:=8) rfl E2520CoreAt4497 E2520CoreAt4505)) (Ladder.pair (f:=row) (a:=4513) (b:=4529) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=4513) (b:=4521) (n:=8) (m:=8) rfl E2520CoreAt4513 E2520CoreAt4521) (Ladder.pair (f:=row) (a:=4529) (b:=4537) (n:=8) (m:=4) rfl E2520CoreAt4529 E2520CoreAt4537))))))

#print axioms E2520Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
