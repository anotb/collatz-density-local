module
public import D37DeltaBloomSet10Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q10Page3360At4883 : Lite.pack q10.test 4883 18 = true := by decide +kernel
theorem q10Page3360At4901 : Lite.pack q10.test 4901 18 = true := by decide +kernel
theorem q10Page3360At4919 : Lite.pack q10.test 4919 18 = true := by decide +kernel
theorem q10Page3360At4937 : Lite.pack q10.test 4937 18 = true := by decide +kernel
theorem q10Page3360At4955 : Lite.pack q10.test 4955 18 = true := by decide +kernel
theorem q10Page3360At4973 : Lite.pack q10.test 4973 18 = true := by decide +kernel
theorem q10Page3360At4991 : Lite.pack q10.test 4991 18 = true := by decide +kernel
theorem q10Page3360At5009 : Lite.pack q10.test 5009 18 = true := by decide +kernel
theorem q10Page3360At5027 : Lite.pack q10.test 5027 18 = true := by decide +kernel
theorem q10Page3360At5045 : Lite.pack q10.test 5045 18 = true := by decide +kernel
theorem q10Page3360At5063 : Lite.pack q10.test 5063 18 = true := by decide +kernel
theorem q10Page3360At5081 : Lite.pack q10.test 5081 18 = true := by decide +kernel
theorem q10Page3360At5099 : Lite.pack q10.test 5099 18 = true := by decide +kernel
theorem q10Page3360At5117 : Lite.pack q10.test 5117 18 = true := by decide +kernel
theorem q10Page3360At5135 : Lite.pack q10.test 5135 18 = true := by decide +kernel
theorem q10Page3360At5153 : Lite.pack q10.test 5153 18 = true := by decide +kernel
theorem q10Page3360At5171 : Lite.pack q10.test 5171 18 = true := by decide +kernel
theorem q10Page3360At5189 : Lite.pack q10.test 5189 18 = true := by decide +kernel
theorem q10Page3360At5207 : Lite.pack q10.test 5207 18 = true := by decide +kernel
theorem q10Page3360At5225 : Lite.pack q10.test 5225 18 = true := by decide +kernel
theorem q10Page3360At5243 : Lite.pack q10.test 5243 18 = true := by decide +kernel
theorem q10Page3360At5261 : Lite.pack q10.test 5261 18 = true := by decide +kernel
theorem q10Page3360At5279 : Lite.pack q10.test 5279 18 = true := by decide +kernel
theorem q10Page3360At5297 : Lite.pack q10.test 5297 18 = true := by decide +kernel
theorem q10Page3360At5315 : Lite.pack q10.test 5315 18 = true := by decide +kernel
theorem q10Page3360At5333 : Lite.pack q10.test 5333 18 = true := by decide +kernel
theorem q10Page3360At5351 : Lite.pack q10.test 5351 18 = true := by decide +kernel
theorem q10Page3360At5369 : Lite.pack q10.test 5369 18 = true := by decide +kernel
theorem q10Page3360At5387 : Lite.pack q10.test 5387 18 = true := by decide +kernel
theorem q10Page3360At5405 : Lite.pack q10.test 5405 18 = true := by decide +kernel
theorem q10Page3360At5423 : Lite.pack q10.test 5423 18 = true := by decide +kernel
theorem q10Page3360At5441 : Lite.pack q10.test 5441 18 = true := by decide +kernel
theorem q10Page3360At5459 : Lite.pack q10.test 5459 18 = true := by decide +kernel
theorem q10Page3360At5477 : Lite.pack q10.test 5477 18 = true := by decide +kernel
theorem q10Page3360At5495 : Lite.pack q10.test 5495 18 = true := by decide +kernel
theorem q10Page3360At5513 : Lite.pack q10.test 5513 18 = true := by decide +kernel
theorem q10Page3360At5531 : Lite.pack q10.test 5531 18 = true := by decide +kernel
theorem q10Page3360At5549 : Lite.pack q10.test 5549 18 = true := by decide +kernel
theorem q10Page3360At5567 : Lite.pack q10.test 5567 18 = true := by decide +kernel
theorem q10Page3360At5585 : Lite.pack q10.test 5585 18 = true := by decide +kernel
theorem q10Page3360At5603 : Lite.pack q10.test 5603 18 = true := by decide +kernel
theorem q10Page3360At5621 : Lite.pack q10.test 5621 18 = true := by decide +kernel
theorem q10Page3360At5639 : Lite.pack q10.test 5639 18 = true := by decide +kernel
theorem q10Page3360At5657 : Lite.pack q10.test 5657 18 = true := by decide +kernel
theorem q10Page3360At5675 : Lite.pack q10.test 5675 18 = true := by decide +kernel
theorem q10Page3360At5693 : Lite.pack q10.test 5693 18 = true := by decide +kernel
theorem q10Page3360At5711 : Lite.pack q10.test 5711 12 = true := by decide +kernel

theorem q10Page3360 : Lite.pack q10.test 4883 840 = true :=
  (Ladder.pair (f:=q10.test) (a:=4883) (b:=5459) (n:=576) (m:=264) rfl (Ladder.pair (f:=q10.test) (a:=4883) (b:=5171) (n:=288) (m:=288) rfl (Ladder.pair (f:=q10.test) (a:=4883) (b:=5027) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=4883) (b:=4955) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=4883) (b:=4919) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=4883) (b:=4901) (n:=18) (m:=18) rfl q10Page3360At4883 q10Page3360At4901) (Ladder.pair (f:=q10.test) (a:=4919) (b:=4937) (n:=18) (m:=18) rfl q10Page3360At4919 q10Page3360At4937)) (Ladder.pair (f:=q10.test) (a:=4955) (b:=4991) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=4955) (b:=4973) (n:=18) (m:=18) rfl q10Page3360At4955 q10Page3360At4973) (Ladder.pair (f:=q10.test) (a:=4991) (b:=5009) (n:=18) (m:=18) rfl q10Page3360At4991 q10Page3360At5009))) (Ladder.pair (f:=q10.test) (a:=5027) (b:=5099) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=5027) (b:=5063) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5027) (b:=5045) (n:=18) (m:=18) rfl q10Page3360At5027 q10Page3360At5045) (Ladder.pair (f:=q10.test) (a:=5063) (b:=5081) (n:=18) (m:=18) rfl q10Page3360At5063 q10Page3360At5081)) (Ladder.pair (f:=q10.test) (a:=5099) (b:=5135) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5099) (b:=5117) (n:=18) (m:=18) rfl q10Page3360At5099 q10Page3360At5117) (Ladder.pair (f:=q10.test) (a:=5135) (b:=5153) (n:=18) (m:=18) rfl q10Page3360At5135 q10Page3360At5153)))) (Ladder.pair (f:=q10.test) (a:=5171) (b:=5315) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=5171) (b:=5243) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=5171) (b:=5207) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5171) (b:=5189) (n:=18) (m:=18) rfl q10Page3360At5171 q10Page3360At5189) (Ladder.pair (f:=q10.test) (a:=5207) (b:=5225) (n:=18) (m:=18) rfl q10Page3360At5207 q10Page3360At5225)) (Ladder.pair (f:=q10.test) (a:=5243) (b:=5279) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5243) (b:=5261) (n:=18) (m:=18) rfl q10Page3360At5243 q10Page3360At5261) (Ladder.pair (f:=q10.test) (a:=5279) (b:=5297) (n:=18) (m:=18) rfl q10Page3360At5279 q10Page3360At5297))) (Ladder.pair (f:=q10.test) (a:=5315) (b:=5387) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=5315) (b:=5351) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5315) (b:=5333) (n:=18) (m:=18) rfl q10Page3360At5315 q10Page3360At5333) (Ladder.pair (f:=q10.test) (a:=5351) (b:=5369) (n:=18) (m:=18) rfl q10Page3360At5351 q10Page3360At5369)) (Ladder.pair (f:=q10.test) (a:=5387) (b:=5423) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5387) (b:=5405) (n:=18) (m:=18) rfl q10Page3360At5387 q10Page3360At5405) (Ladder.pair (f:=q10.test) (a:=5423) (b:=5441) (n:=18) (m:=18) rfl q10Page3360At5423 q10Page3360At5441))))) (Ladder.pair (f:=q10.test) (a:=5459) (b:=5603) (n:=144) (m:=120) rfl (Ladder.pair (f:=q10.test) (a:=5459) (b:=5531) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=5459) (b:=5495) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5459) (b:=5477) (n:=18) (m:=18) rfl q10Page3360At5459 q10Page3360At5477) (Ladder.pair (f:=q10.test) (a:=5495) (b:=5513) (n:=18) (m:=18) rfl q10Page3360At5495 q10Page3360At5513)) (Ladder.pair (f:=q10.test) (a:=5531) (b:=5567) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5531) (b:=5549) (n:=18) (m:=18) rfl q10Page3360At5531 q10Page3360At5549) (Ladder.pair (f:=q10.test) (a:=5567) (b:=5585) (n:=18) (m:=18) rfl q10Page3360At5567 q10Page3360At5585))) (Ladder.pair (f:=q10.test) (a:=5603) (b:=5675) (n:=72) (m:=48) rfl (Ladder.pair (f:=q10.test) (a:=5603) (b:=5639) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=5603) (b:=5621) (n:=18) (m:=18) rfl q10Page3360At5603 q10Page3360At5621) (Ladder.pair (f:=q10.test) (a:=5639) (b:=5657) (n:=18) (m:=18) rfl q10Page3360At5639 q10Page3360At5657)) (Ladder.pair (f:=q10.test) (a:=5675) (b:=5711) (n:=36) (m:=12) rfl (Ladder.pair (f:=q10.test) (a:=5675) (b:=5693) (n:=18) (m:=18) rfl q10Page3360At5675 q10Page3360At5693) q10Page3360At5711))))

#print axioms q10Page3360

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
