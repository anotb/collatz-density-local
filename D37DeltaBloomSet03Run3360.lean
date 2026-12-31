module
public import D37DeltaBloomSet03Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q03Page3360At5093 : Lite.pack q03.test 5093 18 = true := by decide +kernel
theorem q03Page3360At5111 : Lite.pack q03.test 5111 18 = true := by decide +kernel
theorem q03Page3360At5129 : Lite.pack q03.test 5129 18 = true := by decide +kernel
theorem q03Page3360At5147 : Lite.pack q03.test 5147 18 = true := by decide +kernel
theorem q03Page3360At5165 : Lite.pack q03.test 5165 18 = true := by decide +kernel
theorem q03Page3360At5183 : Lite.pack q03.test 5183 18 = true := by decide +kernel
theorem q03Page3360At5201 : Lite.pack q03.test 5201 18 = true := by decide +kernel
theorem q03Page3360At5219 : Lite.pack q03.test 5219 18 = true := by decide +kernel
theorem q03Page3360At5237 : Lite.pack q03.test 5237 18 = true := by decide +kernel
theorem q03Page3360At5255 : Lite.pack q03.test 5255 18 = true := by decide +kernel
theorem q03Page3360At5273 : Lite.pack q03.test 5273 18 = true := by decide +kernel
theorem q03Page3360At5291 : Lite.pack q03.test 5291 18 = true := by decide +kernel
theorem q03Page3360At5309 : Lite.pack q03.test 5309 18 = true := by decide +kernel
theorem q03Page3360At5327 : Lite.pack q03.test 5327 18 = true := by decide +kernel
theorem q03Page3360At5345 : Lite.pack q03.test 5345 18 = true := by decide +kernel
theorem q03Page3360At5363 : Lite.pack q03.test 5363 18 = true := by decide +kernel
theorem q03Page3360At5381 : Lite.pack q03.test 5381 18 = true := by decide +kernel
theorem q03Page3360At5399 : Lite.pack q03.test 5399 11 = true := by decide +kernel

theorem q03Page3360 : Lite.pack q03.test 5093 317 = true :=
  (Ladder.pair (f:=q03.test) (a:=5093) (b:=5381) (n:=288) (m:=29) rfl (Ladder.pair (f:=q03.test) (a:=5093) (b:=5237) (n:=144) (m:=144) rfl (Ladder.pair (f:=q03.test) (a:=5093) (b:=5165) (n:=72) (m:=72) rfl (Ladder.pair (f:=q03.test) (a:=5093) (b:=5129) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=5093) (b:=5111) (n:=18) (m:=18) rfl q03Page3360At5093 q03Page3360At5111) (Ladder.pair (f:=q03.test) (a:=5129) (b:=5147) (n:=18) (m:=18) rfl q03Page3360At5129 q03Page3360At5147)) (Ladder.pair (f:=q03.test) (a:=5165) (b:=5201) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=5165) (b:=5183) (n:=18) (m:=18) rfl q03Page3360At5165 q03Page3360At5183) (Ladder.pair (f:=q03.test) (a:=5201) (b:=5219) (n:=18) (m:=18) rfl q03Page3360At5201 q03Page3360At5219))) (Ladder.pair (f:=q03.test) (a:=5237) (b:=5309) (n:=72) (m:=72) rfl (Ladder.pair (f:=q03.test) (a:=5237) (b:=5273) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=5237) (b:=5255) (n:=18) (m:=18) rfl q03Page3360At5237 q03Page3360At5255) (Ladder.pair (f:=q03.test) (a:=5273) (b:=5291) (n:=18) (m:=18) rfl q03Page3360At5273 q03Page3360At5291)) (Ladder.pair (f:=q03.test) (a:=5309) (b:=5345) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=5309) (b:=5327) (n:=18) (m:=18) rfl q03Page3360At5309 q03Page3360At5327) (Ladder.pair (f:=q03.test) (a:=5345) (b:=5363) (n:=18) (m:=18) rfl q03Page3360At5345 q03Page3360At5363)))) (Ladder.pair (f:=q03.test) (a:=5381) (b:=5399) (n:=18) (m:=11) rfl q03Page3360At5381 q03Page3360At5399))

#print axioms q03Page3360

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
