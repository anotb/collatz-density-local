module
public import SpanHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E2520CoreAt4135 : Lite.pack row 4135 8 = true := by decide +kernel
theorem E2520CoreAt4143 : Lite.pack row 4143 8 = true := by decide +kernel
theorem E2520CoreAt4151 : Lite.pack row 4151 8 = true := by decide +kernel
theorem E2520CoreAt4159 : Lite.pack row 4159 8 = true := by decide +kernel
theorem E2520CoreAt4167 : Lite.pack row 4167 8 = true := by decide +kernel
theorem E2520CoreAt4175 : Lite.pack row 4175 8 = true := by decide +kernel
theorem E2520CoreAt4183 : Lite.pack row 4183 8 = true := by decide +kernel
theorem E2520CoreAt4191 : Lite.pack row 4191 8 = true := by decide +kernel
theorem E2520CoreAt4199 : Lite.pack row 4199 8 = true := by decide +kernel
theorem E2520CoreAt4207 : Lite.pack row 4207 8 = true := by decide +kernel
theorem E2520CoreAt4215 : Lite.pack row 4215 8 = true := by decide +kernel
theorem E2520CoreAt4223 : Lite.pack row 4223 8 = true := by decide +kernel
theorem E2520CoreAt4231 : Lite.pack row 4231 8 = true := by decide +kernel
theorem E2520CoreAt4239 : Lite.pack row 4239 8 = true := by decide +kernel
theorem E2520CoreAt4247 : Lite.pack row 4247 8 = true := by decide +kernel
theorem E2520CoreAt4255 : Lite.pack row 4255 8 = true := by decide +kernel
theorem E2520CoreAt4263 : Lite.pack row 4263 8 = true := by decide +kernel
theorem E2520CoreAt4271 : Lite.pack row 4271 8 = true := by decide +kernel
theorem E2520CoreAt4279 : Lite.pack row 4279 8 = true := by decide +kernel
theorem E2520CoreAt4287 : Lite.pack row 4287 8 = true := by decide +kernel
theorem E2520CoreAt4295 : Lite.pack row 4295 8 = true := by decide +kernel
theorem E2520CoreAt4303 : Lite.pack row 4303 8 = true := by decide +kernel
theorem E2520CoreAt4311 : Lite.pack row 4311 8 = true := by decide +kernel
theorem E2520CoreAt4319 : Lite.pack row 4319 8 = true := by decide +kernel
theorem E2520CoreAt4327 : Lite.pack row 4327 8 = true := by decide +kernel
theorem E2520CoreAt4335 : Lite.pack row 4335 8 = true := by decide +kernel
theorem E2520CoreAt4343 : Lite.pack row 4343 8 = true := by decide +kernel
theorem E2520CoreAt4351 : Lite.pack row 4351 8 = true := by decide +kernel
theorem E2520CoreAt4359 : Lite.pack row 4359 8 = true := by decide +kernel
theorem E2520CoreAt4367 : Lite.pack row 4367 8 = true := by decide +kernel
theorem E2520CoreAt4375 : Lite.pack row 4375 8 = true := by decide +kernel
theorem E2520CoreAt4383 : Lite.pack row 4383 8 = true := by decide +kernel
theorem E2520CoreAt4391 : Lite.pack row 4391 8 = true := by decide +kernel
theorem E2520CoreAt4399 : Lite.pack row 4399 8 = true := by decide +kernel
theorem E2520CoreAt4407 : Lite.pack row 4407 8 = true := by decide +kernel
theorem E2520CoreAt4415 : Lite.pack row 4415 8 = true := by decide +kernel
theorem E2520CoreAt4423 : Lite.pack row 4423 8 = true := by decide +kernel
theorem E2520CoreAt4431 : Lite.pack row 4431 8 = true := by decide +kernel
theorem E2520CoreAt4439 : Lite.pack row 4439 8 = true := by decide +kernel
theorem E2520CoreAt4447 : Lite.pack row 4447 8 = true := by decide +kernel
theorem E2520CoreAt4455 : Lite.pack row 4455 8 = true := by decide +kernel
theorem E2520CoreAt4463 : Lite.pack row 4463 8 = true := by decide +kernel
theorem E2520CoreAt4471 : Lite.pack row 4471 8 = true := by decide +kernel
theorem E2520CoreAt4479 : Lite.pack row 4479 8 = true := by decide +kernel
theorem E2520CoreAt4487 : Lite.pack row 4487 8 = true := by decide +kernel
theorem E2520CoreAt4495 : Lite.pack row 4495 8 = true := by decide +kernel
theorem E2520CoreAt4503 : Lite.pack row 4503 8 = true := by decide +kernel
theorem E2520CoreAt4511 : Lite.pack row 4511 8 = true := by decide +kernel
theorem E2520CoreAt4519 : Lite.pack row 4519 8 = true := by decide +kernel
theorem E2520CoreAt4527 : Lite.pack row 4527 8 = true := by decide +kernel
theorem E2520CoreAt4535 : Lite.pack row 4535 8 = true := by decide +kernel
theorem E2520CoreAt4543 : Lite.pack row 4543 8 = true := by decide +kernel
theorem E2520CoreAt4551 : Lite.pack row 4551 4 = true := by decide +kernel

theorem E2520Core : Lite.pack row 4135 420 = true :=
  (Ladder.pair (f:=row) (a:=4135) (b:=4343) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=4135) (b:=4239) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=4135) (b:=4183) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=4135) (b:=4159) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=4135) (b:=4143) (n:=8) (m:=16) rfl E2520CoreAt4135 (Ladder.pair (f:=row) (a:=4143) (b:=4151) (n:=8) (m:=8) rfl E2520CoreAt4143 E2520CoreAt4151)) (Ladder.pair (f:=row) (a:=4159) (b:=4167) (n:=8) (m:=16) rfl E2520CoreAt4159 (Ladder.pair (f:=row) (a:=4167) (b:=4175) (n:=8) (m:=8) rfl E2520CoreAt4167 E2520CoreAt4175))) (Ladder.pair (f:=row) (a:=4183) (b:=4207) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4183) (b:=4191) (n:=8) (m:=16) rfl E2520CoreAt4183 (Ladder.pair (f:=row) (a:=4191) (b:=4199) (n:=8) (m:=8) rfl E2520CoreAt4191 E2520CoreAt4199)) (Ladder.pair (f:=row) (a:=4207) (b:=4223) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4207) (b:=4215) (n:=8) (m:=8) rfl E2520CoreAt4207 E2520CoreAt4215) (Ladder.pair (f:=row) (a:=4223) (b:=4231) (n:=8) (m:=8) rfl E2520CoreAt4223 E2520CoreAt4231)))) (Ladder.pair (f:=row) (a:=4239) (b:=4287) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=4239) (b:=4263) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=4239) (b:=4247) (n:=8) (m:=16) rfl E2520CoreAt4239 (Ladder.pair (f:=row) (a:=4247) (b:=4255) (n:=8) (m:=8) rfl E2520CoreAt4247 E2520CoreAt4255)) (Ladder.pair (f:=row) (a:=4263) (b:=4271) (n:=8) (m:=16) rfl E2520CoreAt4263 (Ladder.pair (f:=row) (a:=4271) (b:=4279) (n:=8) (m:=8) rfl E2520CoreAt4271 E2520CoreAt4279))) (Ladder.pair (f:=row) (a:=4287) (b:=4311) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4287) (b:=4295) (n:=8) (m:=16) rfl E2520CoreAt4287 (Ladder.pair (f:=row) (a:=4295) (b:=4303) (n:=8) (m:=8) rfl E2520CoreAt4295 E2520CoreAt4303)) (Ladder.pair (f:=row) (a:=4311) (b:=4327) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4311) (b:=4319) (n:=8) (m:=8) rfl E2520CoreAt4311 E2520CoreAt4319) (Ladder.pair (f:=row) (a:=4327) (b:=4335) (n:=8) (m:=8) rfl E2520CoreAt4327 E2520CoreAt4335))))) (Ladder.pair (f:=row) (a:=4343) (b:=4447) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=4343) (b:=4391) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=4343) (b:=4367) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=4343) (b:=4351) (n:=8) (m:=16) rfl E2520CoreAt4343 (Ladder.pair (f:=row) (a:=4351) (b:=4359) (n:=8) (m:=8) rfl E2520CoreAt4351 E2520CoreAt4359)) (Ladder.pair (f:=row) (a:=4367) (b:=4375) (n:=8) (m:=16) rfl E2520CoreAt4367 (Ladder.pair (f:=row) (a:=4375) (b:=4383) (n:=8) (m:=8) rfl E2520CoreAt4375 E2520CoreAt4383))) (Ladder.pair (f:=row) (a:=4391) (b:=4415) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4391) (b:=4399) (n:=8) (m:=16) rfl E2520CoreAt4391 (Ladder.pair (f:=row) (a:=4399) (b:=4407) (n:=8) (m:=8) rfl E2520CoreAt4399 E2520CoreAt4407)) (Ladder.pair (f:=row) (a:=4415) (b:=4431) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4415) (b:=4423) (n:=8) (m:=8) rfl E2520CoreAt4415 E2520CoreAt4423) (Ladder.pair (f:=row) (a:=4431) (b:=4439) (n:=8) (m:=8) rfl E2520CoreAt4431 E2520CoreAt4439)))) (Ladder.pair (f:=row) (a:=4447) (b:=4503) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=4447) (b:=4471) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=4447) (b:=4455) (n:=8) (m:=16) rfl E2520CoreAt4447 (Ladder.pair (f:=row) (a:=4455) (b:=4463) (n:=8) (m:=8) rfl E2520CoreAt4455 E2520CoreAt4463)) (Ladder.pair (f:=row) (a:=4471) (b:=4487) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=4471) (b:=4479) (n:=8) (m:=8) rfl E2520CoreAt4471 E2520CoreAt4479) (Ladder.pair (f:=row) (a:=4487) (b:=4495) (n:=8) (m:=8) rfl E2520CoreAt4487 E2520CoreAt4495))) (Ladder.pair (f:=row) (a:=4503) (b:=4527) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=4503) (b:=4511) (n:=8) (m:=16) rfl E2520CoreAt4503 (Ladder.pair (f:=row) (a:=4511) (b:=4519) (n:=8) (m:=8) rfl E2520CoreAt4511 E2520CoreAt4519)) (Ladder.pair (f:=row) (a:=4527) (b:=4543) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=4527) (b:=4535) (n:=8) (m:=8) rfl E2520CoreAt4527 E2520CoreAt4535) (Ladder.pair (f:=row) (a:=4543) (b:=4551) (n:=8) (m:=4) rfl E2520CoreAt4543 E2520CoreAt4551))))))

#print axioms E2520Core
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
