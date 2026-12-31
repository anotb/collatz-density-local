module
public import D37DeltaBloomSet16Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q16Page3360At4714 : Lite.pack q16.test 4714 18 = true := by decide +kernel
theorem q16Page3360At4732 : Lite.pack q16.test 4732 18 = true := by decide +kernel
theorem q16Page3360At4750 : Lite.pack q16.test 4750 18 = true := by decide +kernel
theorem q16Page3360At4768 : Lite.pack q16.test 4768 18 = true := by decide +kernel
theorem q16Page3360At4786 : Lite.pack q16.test 4786 18 = true := by decide +kernel
theorem q16Page3360At4804 : Lite.pack q16.test 4804 18 = true := by decide +kernel
theorem q16Page3360At4822 : Lite.pack q16.test 4822 18 = true := by decide +kernel
theorem q16Page3360At4840 : Lite.pack q16.test 4840 18 = true := by decide +kernel
theorem q16Page3360At4858 : Lite.pack q16.test 4858 18 = true := by decide +kernel
theorem q16Page3360At4876 : Lite.pack q16.test 4876 18 = true := by decide +kernel
theorem q16Page3360At4894 : Lite.pack q16.test 4894 18 = true := by decide +kernel
theorem q16Page3360At4912 : Lite.pack q16.test 4912 18 = true := by decide +kernel
theorem q16Page3360At4930 : Lite.pack q16.test 4930 18 = true := by decide +kernel
theorem q16Page3360At4948 : Lite.pack q16.test 4948 18 = true := by decide +kernel
theorem q16Page3360At4966 : Lite.pack q16.test 4966 18 = true := by decide +kernel
theorem q16Page3360At4984 : Lite.pack q16.test 4984 18 = true := by decide +kernel
theorem q16Page3360At5002 : Lite.pack q16.test 5002 18 = true := by decide +kernel
theorem q16Page3360At5020 : Lite.pack q16.test 5020 18 = true := by decide +kernel
theorem q16Page3360At5038 : Lite.pack q16.test 5038 18 = true := by decide +kernel
theorem q16Page3360At5056 : Lite.pack q16.test 5056 18 = true := by decide +kernel
theorem q16Page3360At5074 : Lite.pack q16.test 5074 18 = true := by decide +kernel
theorem q16Page3360At5092 : Lite.pack q16.test 5092 18 = true := by decide +kernel
theorem q16Page3360At5110 : Lite.pack q16.test 5110 18 = true := by decide +kernel
theorem q16Page3360At5128 : Lite.pack q16.test 5128 18 = true := by decide +kernel
theorem q16Page3360At5146 : Lite.pack q16.test 5146 18 = true := by decide +kernel
theorem q16Page3360At5164 : Lite.pack q16.test 5164 18 = true := by decide +kernel
theorem q16Page3360At5182 : Lite.pack q16.test 5182 18 = true := by decide +kernel
theorem q16Page3360At5200 : Lite.pack q16.test 5200 18 = true := by decide +kernel
theorem q16Page3360At5218 : Lite.pack q16.test 5218 18 = true := by decide +kernel
theorem q16Page3360At5236 : Lite.pack q16.test 5236 18 = true := by decide +kernel
theorem q16Page3360At5254 : Lite.pack q16.test 5254 18 = true := by decide +kernel
theorem q16Page3360At5272 : Lite.pack q16.test 5272 18 = true := by decide +kernel
theorem q16Page3360At5290 : Lite.pack q16.test 5290 18 = true := by decide +kernel
theorem q16Page3360At5308 : Lite.pack q16.test 5308 18 = true := by decide +kernel
theorem q16Page3360At5326 : Lite.pack q16.test 5326 18 = true := by decide +kernel
theorem q16Page3360At5344 : Lite.pack q16.test 5344 18 = true := by decide +kernel
theorem q16Page3360At5362 : Lite.pack q16.test 5362 18 = true := by decide +kernel
theorem q16Page3360At5380 : Lite.pack q16.test 5380 18 = true := by decide +kernel
theorem q16Page3360At5398 : Lite.pack q16.test 5398 18 = true := by decide +kernel
theorem q16Page3360At5416 : Lite.pack q16.test 5416 18 = true := by decide +kernel
theorem q16Page3360At5434 : Lite.pack q16.test 5434 18 = true := by decide +kernel
theorem q16Page3360At5452 : Lite.pack q16.test 5452 18 = true := by decide +kernel
theorem q16Page3360At5470 : Lite.pack q16.test 5470 18 = true := by decide +kernel
theorem q16Page3360At5488 : Lite.pack q16.test 5488 18 = true := by decide +kernel
theorem q16Page3360At5506 : Lite.pack q16.test 5506 18 = true := by decide +kernel
theorem q16Page3360At5524 : Lite.pack q16.test 5524 18 = true := by decide +kernel
theorem q16Page3360At5542 : Lite.pack q16.test 5542 12 = true := by decide +kernel

theorem q16Page3360 : Lite.pack q16.test 4714 840 = true :=
  (Ladder.pair (f:=q16.test) (a:=4714) (b:=5290) (n:=576) (m:=264) rfl (Ladder.pair (f:=q16.test) (a:=4714) (b:=5002) (n:=288) (m:=288) rfl (Ladder.pair (f:=q16.test) (a:=4714) (b:=4858) (n:=144) (m:=144) rfl (Ladder.pair (f:=q16.test) (a:=4714) (b:=4786) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=4714) (b:=4750) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=4714) (b:=4732) (n:=18) (m:=18) rfl q16Page3360At4714 q16Page3360At4732) (Ladder.pair (f:=q16.test) (a:=4750) (b:=4768) (n:=18) (m:=18) rfl q16Page3360At4750 q16Page3360At4768)) (Ladder.pair (f:=q16.test) (a:=4786) (b:=4822) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=4786) (b:=4804) (n:=18) (m:=18) rfl q16Page3360At4786 q16Page3360At4804) (Ladder.pair (f:=q16.test) (a:=4822) (b:=4840) (n:=18) (m:=18) rfl q16Page3360At4822 q16Page3360At4840))) (Ladder.pair (f:=q16.test) (a:=4858) (b:=4930) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=4858) (b:=4894) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=4858) (b:=4876) (n:=18) (m:=18) rfl q16Page3360At4858 q16Page3360At4876) (Ladder.pair (f:=q16.test) (a:=4894) (b:=4912) (n:=18) (m:=18) rfl q16Page3360At4894 q16Page3360At4912)) (Ladder.pair (f:=q16.test) (a:=4930) (b:=4966) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=4930) (b:=4948) (n:=18) (m:=18) rfl q16Page3360At4930 q16Page3360At4948) (Ladder.pair (f:=q16.test) (a:=4966) (b:=4984) (n:=18) (m:=18) rfl q16Page3360At4966 q16Page3360At4984)))) (Ladder.pair (f:=q16.test) (a:=5002) (b:=5146) (n:=144) (m:=144) rfl (Ladder.pair (f:=q16.test) (a:=5002) (b:=5074) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=5002) (b:=5038) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=5002) (b:=5020) (n:=18) (m:=18) rfl q16Page3360At5002 q16Page3360At5020) (Ladder.pair (f:=q16.test) (a:=5038) (b:=5056) (n:=18) (m:=18) rfl q16Page3360At5038 q16Page3360At5056)) (Ladder.pair (f:=q16.test) (a:=5074) (b:=5110) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=5074) (b:=5092) (n:=18) (m:=18) rfl q16Page3360At5074 q16Page3360At5092) (Ladder.pair (f:=q16.test) (a:=5110) (b:=5128) (n:=18) (m:=18) rfl q16Page3360At5110 q16Page3360At5128))) (Ladder.pair (f:=q16.test) (a:=5146) (b:=5218) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=5146) (b:=5182) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=5146) (b:=5164) (n:=18) (m:=18) rfl q16Page3360At5146 q16Page3360At5164) (Ladder.pair (f:=q16.test) (a:=5182) (b:=5200) (n:=18) (m:=18) rfl q16Page3360At5182 q16Page3360At5200)) (Ladder.pair (f:=q16.test) (a:=5218) (b:=5254) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=5218) (b:=5236) (n:=18) (m:=18) rfl q16Page3360At5218 q16Page3360At5236) (Ladder.pair (f:=q16.test) (a:=5254) (b:=5272) (n:=18) (m:=18) rfl q16Page3360At5254 q16Page3360At5272))))) (Ladder.pair (f:=q16.test) (a:=5290) (b:=5434) (n:=144) (m:=120) rfl (Ladder.pair (f:=q16.test) (a:=5290) (b:=5362) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=5290) (b:=5326) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=5290) (b:=5308) (n:=18) (m:=18) rfl q16Page3360At5290 q16Page3360At5308) (Ladder.pair (f:=q16.test) (a:=5326) (b:=5344) (n:=18) (m:=18) rfl q16Page3360At5326 q16Page3360At5344)) (Ladder.pair (f:=q16.test) (a:=5362) (b:=5398) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=5362) (b:=5380) (n:=18) (m:=18) rfl q16Page3360At5362 q16Page3360At5380) (Ladder.pair (f:=q16.test) (a:=5398) (b:=5416) (n:=18) (m:=18) rfl q16Page3360At5398 q16Page3360At5416))) (Ladder.pair (f:=q16.test) (a:=5434) (b:=5506) (n:=72) (m:=48) rfl (Ladder.pair (f:=q16.test) (a:=5434) (b:=5470) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=5434) (b:=5452) (n:=18) (m:=18) rfl q16Page3360At5434 q16Page3360At5452) (Ladder.pair (f:=q16.test) (a:=5470) (b:=5488) (n:=18) (m:=18) rfl q16Page3360At5470 q16Page3360At5488)) (Ladder.pair (f:=q16.test) (a:=5506) (b:=5542) (n:=36) (m:=12) rfl (Ladder.pair (f:=q16.test) (a:=5506) (b:=5524) (n:=18) (m:=18) rfl q16Page3360At5506 q16Page3360At5524) q16Page3360At5542))))

#print axioms q16Page3360

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
