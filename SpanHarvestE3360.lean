module
public import SpanHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E3360CoreAt4975 : Lite.pack row 4975 8 = true := by decide +kernel
theorem E3360CoreAt4983 : Lite.pack row 4983 8 = true := by decide +kernel
theorem E3360CoreAt4991 : Lite.pack row 4991 8 = true := by decide +kernel
theorem E3360CoreAt4999 : Lite.pack row 4999 8 = true := by decide +kernel
theorem E3360CoreAt5007 : Lite.pack row 5007 8 = true := by decide +kernel
theorem E3360CoreAt5015 : Lite.pack row 5015 8 = true := by decide +kernel
theorem E3360CoreAt5023 : Lite.pack row 5023 8 = true := by decide +kernel
theorem E3360CoreAt5031 : Lite.pack row 5031 8 = true := by decide +kernel
theorem E3360CoreAt5039 : Lite.pack row 5039 8 = true := by decide +kernel
theorem E3360CoreAt5047 : Lite.pack row 5047 8 = true := by decide +kernel
theorem E3360CoreAt5055 : Lite.pack row 5055 8 = true := by decide +kernel
theorem E3360CoreAt5063 : Lite.pack row 5063 8 = true := by decide +kernel
theorem E3360CoreAt5071 : Lite.pack row 5071 8 = true := by decide +kernel
theorem E3360CoreAt5079 : Lite.pack row 5079 8 = true := by decide +kernel
theorem E3360CoreAt5087 : Lite.pack row 5087 8 = true := by decide +kernel
theorem E3360CoreAt5095 : Lite.pack row 5095 8 = true := by decide +kernel
theorem E3360CoreAt5103 : Lite.pack row 5103 8 = true := by decide +kernel
theorem E3360CoreAt5111 : Lite.pack row 5111 8 = true := by decide +kernel
theorem E3360CoreAt5119 : Lite.pack row 5119 8 = true := by decide +kernel
theorem E3360CoreAt5127 : Lite.pack row 5127 8 = true := by decide +kernel
theorem E3360CoreAt5135 : Lite.pack row 5135 8 = true := by decide +kernel
theorem E3360CoreAt5143 : Lite.pack row 5143 8 = true := by decide +kernel
theorem E3360CoreAt5151 : Lite.pack row 5151 8 = true := by decide +kernel
theorem E3360CoreAt5159 : Lite.pack row 5159 8 = true := by decide +kernel
theorem E3360CoreAt5167 : Lite.pack row 5167 8 = true := by decide +kernel
theorem E3360CoreAt5175 : Lite.pack row 5175 8 = true := by decide +kernel
theorem E3360CoreAt5183 : Lite.pack row 5183 8 = true := by decide +kernel
theorem E3360CoreAt5191 : Lite.pack row 5191 8 = true := by decide +kernel
theorem E3360CoreAt5199 : Lite.pack row 5199 8 = true := by decide +kernel
theorem E3360CoreAt5207 : Lite.pack row 5207 8 = true := by decide +kernel
theorem E3360CoreAt5215 : Lite.pack row 5215 8 = true := by decide +kernel
theorem E3360CoreAt5223 : Lite.pack row 5223 8 = true := by decide +kernel
theorem E3360CoreAt5231 : Lite.pack row 5231 8 = true := by decide +kernel
theorem E3360CoreAt5239 : Lite.pack row 5239 8 = true := by decide +kernel
theorem E3360CoreAt5247 : Lite.pack row 5247 8 = true := by decide +kernel
theorem E3360CoreAt5255 : Lite.pack row 5255 8 = true := by decide +kernel
theorem E3360CoreAt5263 : Lite.pack row 5263 8 = true := by decide +kernel
theorem E3360CoreAt5271 : Lite.pack row 5271 8 = true := by decide +kernel
theorem E3360CoreAt5279 : Lite.pack row 5279 8 = true := by decide +kernel
theorem E3360CoreAt5287 : Lite.pack row 5287 8 = true := by decide +kernel
theorem E3360CoreAt5295 : Lite.pack row 5295 8 = true := by decide +kernel
theorem E3360CoreAt5303 : Lite.pack row 5303 8 = true := by decide +kernel
theorem E3360CoreAt5311 : Lite.pack row 5311 8 = true := by decide +kernel
theorem E3360CoreAt5319 : Lite.pack row 5319 8 = true := by decide +kernel
theorem E3360CoreAt5327 : Lite.pack row 5327 8 = true := by decide +kernel
theorem E3360CoreAt5335 : Lite.pack row 5335 8 = true := by decide +kernel
theorem E3360CoreAt5343 : Lite.pack row 5343 8 = true := by decide +kernel
theorem E3360CoreAt5351 : Lite.pack row 5351 8 = true := by decide +kernel
theorem E3360CoreAt5359 : Lite.pack row 5359 8 = true := by decide +kernel
theorem E3360CoreAt5367 : Lite.pack row 5367 8 = true := by decide +kernel
theorem E3360CoreAt5375 : Lite.pack row 5375 8 = true := by decide +kernel
theorem E3360CoreAt5383 : Lite.pack row 5383 8 = true := by decide +kernel
theorem E3360CoreAt5391 : Lite.pack row 5391 4 = true := by decide +kernel

theorem E3360Core : Lite.pack row 4975 420 = true :=
  (Ladder.pair (f:=row) (a:=4975) (b:=5183) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=4975) (b:=5079) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=4975) (b:=5023) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=4975) (b:=4999) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=4975) (b:=4983) (n:=8) (m:=16) rfl E3360CoreAt4975 (Ladder.pair (f:=row) (a:=4983) (b:=4991) (n:=8) (m:=8) rfl E3360CoreAt4983 E3360CoreAt4991)) (Ladder.pair (f:=row) (a:=4999) (b:=5007) (n:=8) (m:=16) rfl E3360CoreAt4999 (Ladder.pair (f:=row) (a:=5007) (b:=5015) (n:=8) (m:=8) rfl E3360CoreAt5007 E3360CoreAt5015))) (Ladder.pair (f:=row) (a:=5023) (b:=5047) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5023) (b:=5031) (n:=8) (m:=16) rfl E3360CoreAt5023 (Ladder.pair (f:=row) (a:=5031) (b:=5039) (n:=8) (m:=8) rfl E3360CoreAt5031 E3360CoreAt5039)) (Ladder.pair (f:=row) (a:=5047) (b:=5063) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5047) (b:=5055) (n:=8) (m:=8) rfl E3360CoreAt5047 E3360CoreAt5055) (Ladder.pair (f:=row) (a:=5063) (b:=5071) (n:=8) (m:=8) rfl E3360CoreAt5063 E3360CoreAt5071)))) (Ladder.pair (f:=row) (a:=5079) (b:=5127) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5079) (b:=5103) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5079) (b:=5087) (n:=8) (m:=16) rfl E3360CoreAt5079 (Ladder.pair (f:=row) (a:=5087) (b:=5095) (n:=8) (m:=8) rfl E3360CoreAt5087 E3360CoreAt5095)) (Ladder.pair (f:=row) (a:=5103) (b:=5111) (n:=8) (m:=16) rfl E3360CoreAt5103 (Ladder.pair (f:=row) (a:=5111) (b:=5119) (n:=8) (m:=8) rfl E3360CoreAt5111 E3360CoreAt5119))) (Ladder.pair (f:=row) (a:=5127) (b:=5151) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5127) (b:=5135) (n:=8) (m:=16) rfl E3360CoreAt5127 (Ladder.pair (f:=row) (a:=5135) (b:=5143) (n:=8) (m:=8) rfl E3360CoreAt5135 E3360CoreAt5143)) (Ladder.pair (f:=row) (a:=5151) (b:=5167) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5151) (b:=5159) (n:=8) (m:=8) rfl E3360CoreAt5151 E3360CoreAt5159) (Ladder.pair (f:=row) (a:=5167) (b:=5175) (n:=8) (m:=8) rfl E3360CoreAt5167 E3360CoreAt5175))))) (Ladder.pair (f:=row) (a:=5183) (b:=5287) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=5183) (b:=5231) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5183) (b:=5207) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5183) (b:=5191) (n:=8) (m:=16) rfl E3360CoreAt5183 (Ladder.pair (f:=row) (a:=5191) (b:=5199) (n:=8) (m:=8) rfl E3360CoreAt5191 E3360CoreAt5199)) (Ladder.pair (f:=row) (a:=5207) (b:=5215) (n:=8) (m:=16) rfl E3360CoreAt5207 (Ladder.pair (f:=row) (a:=5215) (b:=5223) (n:=8) (m:=8) rfl E3360CoreAt5215 E3360CoreAt5223))) (Ladder.pair (f:=row) (a:=5231) (b:=5255) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5231) (b:=5239) (n:=8) (m:=16) rfl E3360CoreAt5231 (Ladder.pair (f:=row) (a:=5239) (b:=5247) (n:=8) (m:=8) rfl E3360CoreAt5239 E3360CoreAt5247)) (Ladder.pair (f:=row) (a:=5255) (b:=5271) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5255) (b:=5263) (n:=8) (m:=8) rfl E3360CoreAt5255 E3360CoreAt5263) (Ladder.pair (f:=row) (a:=5271) (b:=5279) (n:=8) (m:=8) rfl E3360CoreAt5271 E3360CoreAt5279)))) (Ladder.pair (f:=row) (a:=5287) (b:=5343) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=5287) (b:=5311) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5287) (b:=5295) (n:=8) (m:=16) rfl E3360CoreAt5287 (Ladder.pair (f:=row) (a:=5295) (b:=5303) (n:=8) (m:=8) rfl E3360CoreAt5295 E3360CoreAt5303)) (Ladder.pair (f:=row) (a:=5311) (b:=5327) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5311) (b:=5319) (n:=8) (m:=8) rfl E3360CoreAt5311 E3360CoreAt5319) (Ladder.pair (f:=row) (a:=5327) (b:=5335) (n:=8) (m:=8) rfl E3360CoreAt5327 E3360CoreAt5335))) (Ladder.pair (f:=row) (a:=5343) (b:=5367) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=5343) (b:=5351) (n:=8) (m:=16) rfl E3360CoreAt5343 (Ladder.pair (f:=row) (a:=5351) (b:=5359) (n:=8) (m:=8) rfl E3360CoreAt5351 E3360CoreAt5359)) (Ladder.pair (f:=row) (a:=5367) (b:=5383) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=5367) (b:=5375) (n:=8) (m:=8) rfl E3360CoreAt5367 E3360CoreAt5375) (Ladder.pair (f:=row) (a:=5383) (b:=5391) (n:=8) (m:=4) rfl E3360CoreAt5383 E3360CoreAt5391))))))

#print axioms E3360Core
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
