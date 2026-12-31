module
public import D37DeltaBloomSet16Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q16Page1680At3034 : Lite.pack q16.test 3034 18 = true := by decide +kernel
theorem q16Page1680At3052 : Lite.pack q16.test 3052 18 = true := by decide +kernel
theorem q16Page1680At3070 : Lite.pack q16.test 3070 18 = true := by decide +kernel
theorem q16Page1680At3088 : Lite.pack q16.test 3088 18 = true := by decide +kernel
theorem q16Page1680At3106 : Lite.pack q16.test 3106 18 = true := by decide +kernel
theorem q16Page1680At3124 : Lite.pack q16.test 3124 18 = true := by decide +kernel
theorem q16Page1680At3142 : Lite.pack q16.test 3142 18 = true := by decide +kernel
theorem q16Page1680At3160 : Lite.pack q16.test 3160 18 = true := by decide +kernel
theorem q16Page1680At3178 : Lite.pack q16.test 3178 18 = true := by decide +kernel
theorem q16Page1680At3196 : Lite.pack q16.test 3196 18 = true := by decide +kernel
theorem q16Page1680At3214 : Lite.pack q16.test 3214 18 = true := by decide +kernel
theorem q16Page1680At3232 : Lite.pack q16.test 3232 18 = true := by decide +kernel
theorem q16Page1680At3250 : Lite.pack q16.test 3250 18 = true := by decide +kernel
theorem q16Page1680At3268 : Lite.pack q16.test 3268 18 = true := by decide +kernel
theorem q16Page1680At3286 : Lite.pack q16.test 3286 18 = true := by decide +kernel
theorem q16Page1680At3304 : Lite.pack q16.test 3304 18 = true := by decide +kernel
theorem q16Page1680At3322 : Lite.pack q16.test 3322 18 = true := by decide +kernel
theorem q16Page1680At3340 : Lite.pack q16.test 3340 18 = true := by decide +kernel
theorem q16Page1680At3358 : Lite.pack q16.test 3358 18 = true := by decide +kernel
theorem q16Page1680At3376 : Lite.pack q16.test 3376 18 = true := by decide +kernel
theorem q16Page1680At3394 : Lite.pack q16.test 3394 18 = true := by decide +kernel
theorem q16Page1680At3412 : Lite.pack q16.test 3412 18 = true := by decide +kernel
theorem q16Page1680At3430 : Lite.pack q16.test 3430 18 = true := by decide +kernel
theorem q16Page1680At3448 : Lite.pack q16.test 3448 18 = true := by decide +kernel
theorem q16Page1680At3466 : Lite.pack q16.test 3466 18 = true := by decide +kernel
theorem q16Page1680At3484 : Lite.pack q16.test 3484 18 = true := by decide +kernel
theorem q16Page1680At3502 : Lite.pack q16.test 3502 18 = true := by decide +kernel
theorem q16Page1680At3520 : Lite.pack q16.test 3520 18 = true := by decide +kernel
theorem q16Page1680At3538 : Lite.pack q16.test 3538 18 = true := by decide +kernel
theorem q16Page1680At3556 : Lite.pack q16.test 3556 18 = true := by decide +kernel
theorem q16Page1680At3574 : Lite.pack q16.test 3574 18 = true := by decide +kernel
theorem q16Page1680At3592 : Lite.pack q16.test 3592 18 = true := by decide +kernel
theorem q16Page1680At3610 : Lite.pack q16.test 3610 18 = true := by decide +kernel
theorem q16Page1680At3628 : Lite.pack q16.test 3628 18 = true := by decide +kernel
theorem q16Page1680At3646 : Lite.pack q16.test 3646 18 = true := by decide +kernel
theorem q16Page1680At3664 : Lite.pack q16.test 3664 18 = true := by decide +kernel
theorem q16Page1680At3682 : Lite.pack q16.test 3682 18 = true := by decide +kernel
theorem q16Page1680At3700 : Lite.pack q16.test 3700 18 = true := by decide +kernel
theorem q16Page1680At3718 : Lite.pack q16.test 3718 18 = true := by decide +kernel
theorem q16Page1680At3736 : Lite.pack q16.test 3736 18 = true := by decide +kernel
theorem q16Page1680At3754 : Lite.pack q16.test 3754 18 = true := by decide +kernel
theorem q16Page1680At3772 : Lite.pack q16.test 3772 18 = true := by decide +kernel
theorem q16Page1680At3790 : Lite.pack q16.test 3790 18 = true := by decide +kernel
theorem q16Page1680At3808 : Lite.pack q16.test 3808 18 = true := by decide +kernel
theorem q16Page1680At3826 : Lite.pack q16.test 3826 18 = true := by decide +kernel
theorem q16Page1680At3844 : Lite.pack q16.test 3844 18 = true := by decide +kernel
theorem q16Page1680At3862 : Lite.pack q16.test 3862 12 = true := by decide +kernel

theorem q16Page1680 : Lite.pack q16.test 3034 840 = true :=
  (Ladder.pair (f:=q16.test) (a:=3034) (b:=3610) (n:=576) (m:=264) rfl (Ladder.pair (f:=q16.test) (a:=3034) (b:=3322) (n:=288) (m:=288) rfl (Ladder.pair (f:=q16.test) (a:=3034) (b:=3178) (n:=144) (m:=144) rfl (Ladder.pair (f:=q16.test) (a:=3034) (b:=3106) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=3034) (b:=3070) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3034) (b:=3052) (n:=18) (m:=18) rfl q16Page1680At3034 q16Page1680At3052) (Ladder.pair (f:=q16.test) (a:=3070) (b:=3088) (n:=18) (m:=18) rfl q16Page1680At3070 q16Page1680At3088)) (Ladder.pair (f:=q16.test) (a:=3106) (b:=3142) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3106) (b:=3124) (n:=18) (m:=18) rfl q16Page1680At3106 q16Page1680At3124) (Ladder.pair (f:=q16.test) (a:=3142) (b:=3160) (n:=18) (m:=18) rfl q16Page1680At3142 q16Page1680At3160))) (Ladder.pair (f:=q16.test) (a:=3178) (b:=3250) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=3178) (b:=3214) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3178) (b:=3196) (n:=18) (m:=18) rfl q16Page1680At3178 q16Page1680At3196) (Ladder.pair (f:=q16.test) (a:=3214) (b:=3232) (n:=18) (m:=18) rfl q16Page1680At3214 q16Page1680At3232)) (Ladder.pair (f:=q16.test) (a:=3250) (b:=3286) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3250) (b:=3268) (n:=18) (m:=18) rfl q16Page1680At3250 q16Page1680At3268) (Ladder.pair (f:=q16.test) (a:=3286) (b:=3304) (n:=18) (m:=18) rfl q16Page1680At3286 q16Page1680At3304)))) (Ladder.pair (f:=q16.test) (a:=3322) (b:=3466) (n:=144) (m:=144) rfl (Ladder.pair (f:=q16.test) (a:=3322) (b:=3394) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=3322) (b:=3358) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3322) (b:=3340) (n:=18) (m:=18) rfl q16Page1680At3322 q16Page1680At3340) (Ladder.pair (f:=q16.test) (a:=3358) (b:=3376) (n:=18) (m:=18) rfl q16Page1680At3358 q16Page1680At3376)) (Ladder.pair (f:=q16.test) (a:=3394) (b:=3430) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3394) (b:=3412) (n:=18) (m:=18) rfl q16Page1680At3394 q16Page1680At3412) (Ladder.pair (f:=q16.test) (a:=3430) (b:=3448) (n:=18) (m:=18) rfl q16Page1680At3430 q16Page1680At3448))) (Ladder.pair (f:=q16.test) (a:=3466) (b:=3538) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=3466) (b:=3502) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3466) (b:=3484) (n:=18) (m:=18) rfl q16Page1680At3466 q16Page1680At3484) (Ladder.pair (f:=q16.test) (a:=3502) (b:=3520) (n:=18) (m:=18) rfl q16Page1680At3502 q16Page1680At3520)) (Ladder.pair (f:=q16.test) (a:=3538) (b:=3574) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3538) (b:=3556) (n:=18) (m:=18) rfl q16Page1680At3538 q16Page1680At3556) (Ladder.pair (f:=q16.test) (a:=3574) (b:=3592) (n:=18) (m:=18) rfl q16Page1680At3574 q16Page1680At3592))))) (Ladder.pair (f:=q16.test) (a:=3610) (b:=3754) (n:=144) (m:=120) rfl (Ladder.pair (f:=q16.test) (a:=3610) (b:=3682) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=3610) (b:=3646) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3610) (b:=3628) (n:=18) (m:=18) rfl q16Page1680At3610 q16Page1680At3628) (Ladder.pair (f:=q16.test) (a:=3646) (b:=3664) (n:=18) (m:=18) rfl q16Page1680At3646 q16Page1680At3664)) (Ladder.pair (f:=q16.test) (a:=3682) (b:=3718) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3682) (b:=3700) (n:=18) (m:=18) rfl q16Page1680At3682 q16Page1680At3700) (Ladder.pair (f:=q16.test) (a:=3718) (b:=3736) (n:=18) (m:=18) rfl q16Page1680At3718 q16Page1680At3736))) (Ladder.pair (f:=q16.test) (a:=3754) (b:=3826) (n:=72) (m:=48) rfl (Ladder.pair (f:=q16.test) (a:=3754) (b:=3790) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=3754) (b:=3772) (n:=18) (m:=18) rfl q16Page1680At3754 q16Page1680At3772) (Ladder.pair (f:=q16.test) (a:=3790) (b:=3808) (n:=18) (m:=18) rfl q16Page1680At3790 q16Page1680At3808)) (Ladder.pair (f:=q16.test) (a:=3826) (b:=3862) (n:=36) (m:=12) rfl (Ladder.pair (f:=q16.test) (a:=3826) (b:=3844) (n:=18) (m:=18) rfl q16Page1680At3826 q16Page1680At3844) q16Page1680At3862))))

#print axioms q16Page1680

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
