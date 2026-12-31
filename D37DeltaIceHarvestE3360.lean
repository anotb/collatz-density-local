module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E3360CoreAt4961 : Lite.pack row 4961 8 = true := by decide +kernel
theorem E3360CoreAt4969 : Lite.pack row 4969 8 = true := by decide +kernel
theorem E3360CoreAt4977 : Lite.pack row 4977 8 = true := by decide +kernel
theorem E3360CoreAt4985 : Lite.pack row 4985 8 = true := by decide +kernel
theorem E3360CoreAt4993 : Lite.pack row 4993 8 = true := by decide +kernel
theorem E3360CoreAt5001 : Lite.pack row 5001 8 = true := by decide +kernel
theorem E3360CoreAt5009 : Lite.pack row 5009 8 = true := by decide +kernel
theorem E3360CoreAt5017 : Lite.pack row 5017 8 = true := by decide +kernel
theorem E3360CoreAt5025 : Lite.pack row 5025 8 = true := by decide +kernel
theorem E3360CoreAt5033 : Lite.pack row 5033 8 = true := by decide +kernel
theorem E3360CoreAt5041 : Lite.pack row 5041 8 = true := by decide +kernel
theorem E3360CoreAt5049 : Lite.pack row 5049 8 = true := by decide +kernel
theorem E3360CoreAt5057 : Lite.pack row 5057 8 = true := by decide +kernel
theorem E3360CoreAt5065 : Lite.pack row 5065 8 = true := by decide +kernel
theorem E3360CoreAt5073 : Lite.pack row 5073 8 = true := by decide +kernel
theorem E3360CoreAt5081 : Lite.pack row 5081 8 = true := by decide +kernel
theorem E3360CoreAt5089 : Lite.pack row 5089 8 = true := by decide +kernel
theorem E3360CoreAt5097 : Lite.pack row 5097 8 = true := by decide +kernel
theorem E3360CoreAt5105 : Lite.pack row 5105 8 = true := by decide +kernel
theorem E3360CoreAt5113 : Lite.pack row 5113 8 = true := by decide +kernel
theorem E3360CoreAt5121 : Lite.pack row 5121 8 = true := by decide +kernel
theorem E3360CoreAt5129 : Lite.pack row 5129 8 = true := by decide +kernel
theorem E3360CoreAt5137 : Lite.pack row 5137 8 = true := by decide +kernel
theorem E3360CoreAt5145 : Lite.pack row 5145 8 = true := by decide +kernel
theorem E3360CoreAt5153 : Lite.pack row 5153 8 = true := by decide +kernel
theorem E3360CoreAt5161 : Lite.pack row 5161 8 = true := by decide +kernel
theorem E3360CoreAt5169 : Lite.pack row 5169 8 = true := by decide +kernel
theorem E3360CoreAt5177 : Lite.pack row 5177 8 = true := by decide +kernel
theorem E3360CoreAt5185 : Lite.pack row 5185 8 = true := by decide +kernel
theorem E3360CoreAt5193 : Lite.pack row 5193 8 = true := by decide +kernel
theorem E3360CoreAt5201 : Lite.pack row 5201 8 = true := by decide +kernel
theorem E3360CoreAt5209 : Lite.pack row 5209 8 = true := by decide +kernel
theorem E3360CoreAt5217 : Lite.pack row 5217 8 = true := by decide +kernel
theorem E3360CoreAt5225 : Lite.pack row 5225 8 = true := by decide +kernel
theorem E3360CoreAt5233 : Lite.pack row 5233 8 = true := by decide +kernel
theorem E3360CoreAt5241 : Lite.pack row 5241 8 = true := by decide +kernel
theorem E3360CoreAt5249 : Lite.pack row 5249 8 = true := by decide +kernel
theorem E3360CoreAt5257 : Lite.pack row 5257 8 = true := by decide +kernel
theorem E3360CoreAt5265 : Lite.pack row 5265 8 = true := by decide +kernel
theorem E3360CoreAt5273 : Lite.pack row 5273 8 = true := by decide +kernel
theorem E3360CoreAt5281 : Lite.pack row 5281 8 = true := by decide +kernel
theorem E3360CoreAt5289 : Lite.pack row 5289 8 = true := by decide +kernel
theorem E3360CoreAt5297 : Lite.pack row 5297 8 = true := by decide +kernel
theorem E3360CoreAt5305 : Lite.pack row 5305 8 = true := by decide +kernel
theorem E3360CoreAt5313 : Lite.pack row 5313 8 = true := by decide +kernel
theorem E3360CoreAt5321 : Lite.pack row 5321 8 = true := by decide +kernel
theorem E3360CoreAt5329 : Lite.pack row 5329 8 = true := by decide +kernel
theorem E3360CoreAt5337 : Lite.pack row 5337 8 = true := by decide +kernel
theorem E3360CoreAt5345 : Lite.pack row 5345 8 = true := by decide +kernel
theorem E3360CoreAt5353 : Lite.pack row 5353 8 = true := by decide +kernel
theorem E3360CoreAt5361 : Lite.pack row 5361 8 = true := by decide +kernel
theorem E3360CoreAt5369 : Lite.pack row 5369 8 = true := by decide +kernel
theorem E3360CoreAt5377 : Lite.pack row 5377 4 = true := by decide +kernel

theorem E3360Core : Lite.pack row 4961 420 = true :=
  (Ladder.pair (f:=row) (a:=4961) (b:=5169) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=4961) (b:=5065) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=4961) (b:=5009) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=4961) (b:=4985) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=4961) (b:=4969) (n:=8) (m:=16) rfl E3360CoreAt4961 (Ladder.pair (f:=row) (a:=4969) (b:=4977) (n:=8) (m:=8) rfl E3360CoreAt4969 E3360CoreAt4977)) (Ladder.pair (f:=row) (a:=4985) (b:=4993) (n:=8) (m:=16) rfl E3360CoreAt4985 (Ladder.pair (f:=row) (a:=4993) (b:=5001) (n:=8) (m:=8) rfl E3360CoreAt4993 E3360CoreAt5001))) (Ladder.pair (f:=row) (a:=5009) (b:=5033) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5009) (b:=5017) (n:=8) (m:=16) rfl E3360CoreAt5009 (Ladder.pair (f:=row) (a:=5017) (b:=5025) (n:=8) (m:=8) rfl E3360CoreAt5017 E3360CoreAt5025)) (Ladder.pair (f:=row) (a:=5033) (b:=5049) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5033) (b:=5041) (n:=8) (m:=8) rfl E3360CoreAt5033 E3360CoreAt5041) (Ladder.pair (f:=row) (a:=5049) (b:=5057) (n:=8) (m:=8) rfl E3360CoreAt5049 E3360CoreAt5057)))) (Ladder.pair (f:=row) (a:=5065) (b:=5113) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5065) (b:=5089) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5065) (b:=5073) (n:=8) (m:=16) rfl E3360CoreAt5065 (Ladder.pair (f:=row) (a:=5073) (b:=5081) (n:=8) (m:=8) rfl E3360CoreAt5073 E3360CoreAt5081)) (Ladder.pair (f:=row) (a:=5089) (b:=5097) (n:=8) (m:=16) rfl E3360CoreAt5089 (Ladder.pair (f:=row) (a:=5097) (b:=5105) (n:=8) (m:=8) rfl E3360CoreAt5097 E3360CoreAt5105))) (Ladder.pair (f:=row) (a:=5113) (b:=5137) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5113) (b:=5121) (n:=8) (m:=16) rfl E3360CoreAt5113 (Ladder.pair (f:=row) (a:=5121) (b:=5129) (n:=8) (m:=8) rfl E3360CoreAt5121 E3360CoreAt5129)) (Ladder.pair (f:=row) (a:=5137) (b:=5153) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5137) (b:=5145) (n:=8) (m:=8) rfl E3360CoreAt5137 E3360CoreAt5145) (Ladder.pair (f:=row) (a:=5153) (b:=5161) (n:=8) (m:=8) rfl E3360CoreAt5153 E3360CoreAt5161))))) (Ladder.pair (f:=row) (a:=5169) (b:=5273) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=5169) (b:=5217) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5169) (b:=5193) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5169) (b:=5177) (n:=8) (m:=16) rfl E3360CoreAt5169 (Ladder.pair (f:=row) (a:=5177) (b:=5185) (n:=8) (m:=8) rfl E3360CoreAt5177 E3360CoreAt5185)) (Ladder.pair (f:=row) (a:=5193) (b:=5201) (n:=8) (m:=16) rfl E3360CoreAt5193 (Ladder.pair (f:=row) (a:=5201) (b:=5209) (n:=8) (m:=8) rfl E3360CoreAt5201 E3360CoreAt5209))) (Ladder.pair (f:=row) (a:=5217) (b:=5241) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5217) (b:=5225) (n:=8) (m:=16) rfl E3360CoreAt5217 (Ladder.pair (f:=row) (a:=5225) (b:=5233) (n:=8) (m:=8) rfl E3360CoreAt5225 E3360CoreAt5233)) (Ladder.pair (f:=row) (a:=5241) (b:=5257) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5241) (b:=5249) (n:=8) (m:=8) rfl E3360CoreAt5241 E3360CoreAt5249) (Ladder.pair (f:=row) (a:=5257) (b:=5265) (n:=8) (m:=8) rfl E3360CoreAt5257 E3360CoreAt5265)))) (Ladder.pair (f:=row) (a:=5273) (b:=5329) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=5273) (b:=5297) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5273) (b:=5281) (n:=8) (m:=16) rfl E3360CoreAt5273 (Ladder.pair (f:=row) (a:=5281) (b:=5289) (n:=8) (m:=8) rfl E3360CoreAt5281 E3360CoreAt5289)) (Ladder.pair (f:=row) (a:=5297) (b:=5313) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5297) (b:=5305) (n:=8) (m:=8) rfl E3360CoreAt5297 E3360CoreAt5305) (Ladder.pair (f:=row) (a:=5313) (b:=5321) (n:=8) (m:=8) rfl E3360CoreAt5313 E3360CoreAt5321))) (Ladder.pair (f:=row) (a:=5329) (b:=5353) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=5329) (b:=5337) (n:=8) (m:=16) rfl E3360CoreAt5329 (Ladder.pair (f:=row) (a:=5337) (b:=5345) (n:=8) (m:=8) rfl E3360CoreAt5337 E3360CoreAt5345)) (Ladder.pair (f:=row) (a:=5353) (b:=5369) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=5353) (b:=5361) (n:=8) (m:=8) rfl E3360CoreAt5353 E3360CoreAt5361) (Ladder.pair (f:=row) (a:=5369) (b:=5377) (n:=8) (m:=4) rfl E3360CoreAt5369 E3360CoreAt5377))))))

#print axioms E3360Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
