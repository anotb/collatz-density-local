module
public import D37DeltaBloomSet09Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q09Page1680At3249 : Lite.pack q09.test 3249 18 = true := by decide +kernel
theorem q09Page1680At3267 : Lite.pack q09.test 3267 18 = true := by decide +kernel
theorem q09Page1680At3285 : Lite.pack q09.test 3285 18 = true := by decide +kernel
theorem q09Page1680At3303 : Lite.pack q09.test 3303 18 = true := by decide +kernel
theorem q09Page1680At3321 : Lite.pack q09.test 3321 18 = true := by decide +kernel
theorem q09Page1680At3339 : Lite.pack q09.test 3339 18 = true := by decide +kernel
theorem q09Page1680At3357 : Lite.pack q09.test 3357 18 = true := by decide +kernel
theorem q09Page1680At3375 : Lite.pack q09.test 3375 18 = true := by decide +kernel
theorem q09Page1680At3393 : Lite.pack q09.test 3393 18 = true := by decide +kernel
theorem q09Page1680At3411 : Lite.pack q09.test 3411 18 = true := by decide +kernel
theorem q09Page1680At3429 : Lite.pack q09.test 3429 18 = true := by decide +kernel
theorem q09Page1680At3447 : Lite.pack q09.test 3447 18 = true := by decide +kernel
theorem q09Page1680At3465 : Lite.pack q09.test 3465 18 = true := by decide +kernel
theorem q09Page1680At3483 : Lite.pack q09.test 3483 18 = true := by decide +kernel
theorem q09Page1680At3501 : Lite.pack q09.test 3501 18 = true := by decide +kernel
theorem q09Page1680At3519 : Lite.pack q09.test 3519 18 = true := by decide +kernel
theorem q09Page1680At3537 : Lite.pack q09.test 3537 18 = true := by decide +kernel
theorem q09Page1680At3555 : Lite.pack q09.test 3555 18 = true := by decide +kernel
theorem q09Page1680At3573 : Lite.pack q09.test 3573 18 = true := by decide +kernel
theorem q09Page1680At3591 : Lite.pack q09.test 3591 18 = true := by decide +kernel
theorem q09Page1680At3609 : Lite.pack q09.test 3609 18 = true := by decide +kernel
theorem q09Page1680At3627 : Lite.pack q09.test 3627 18 = true := by decide +kernel
theorem q09Page1680At3645 : Lite.pack q09.test 3645 18 = true := by decide +kernel
theorem q09Page1680At3663 : Lite.pack q09.test 3663 18 = true := by decide +kernel
theorem q09Page1680At3681 : Lite.pack q09.test 3681 18 = true := by decide +kernel
theorem q09Page1680At3699 : Lite.pack q09.test 3699 18 = true := by decide +kernel
theorem q09Page1680At3717 : Lite.pack q09.test 3717 18 = true := by decide +kernel
theorem q09Page1680At3735 : Lite.pack q09.test 3735 18 = true := by decide +kernel
theorem q09Page1680At3753 : Lite.pack q09.test 3753 18 = true := by decide +kernel
theorem q09Page1680At3771 : Lite.pack q09.test 3771 18 = true := by decide +kernel
theorem q09Page1680At3789 : Lite.pack q09.test 3789 18 = true := by decide +kernel
theorem q09Page1680At3807 : Lite.pack q09.test 3807 18 = true := by decide +kernel
theorem q09Page1680At3825 : Lite.pack q09.test 3825 18 = true := by decide +kernel
theorem q09Page1680At3843 : Lite.pack q09.test 3843 18 = true := by decide +kernel
theorem q09Page1680At3861 : Lite.pack q09.test 3861 18 = true := by decide +kernel
theorem q09Page1680At3879 : Lite.pack q09.test 3879 18 = true := by decide +kernel
theorem q09Page1680At3897 : Lite.pack q09.test 3897 18 = true := by decide +kernel
theorem q09Page1680At3915 : Lite.pack q09.test 3915 18 = true := by decide +kernel
theorem q09Page1680At3933 : Lite.pack q09.test 3933 18 = true := by decide +kernel
theorem q09Page1680At3951 : Lite.pack q09.test 3951 18 = true := by decide +kernel
theorem q09Page1680At3969 : Lite.pack q09.test 3969 18 = true := by decide +kernel
theorem q09Page1680At3987 : Lite.pack q09.test 3987 18 = true := by decide +kernel
theorem q09Page1680At4005 : Lite.pack q09.test 4005 18 = true := by decide +kernel
theorem q09Page1680At4023 : Lite.pack q09.test 4023 18 = true := by decide +kernel
theorem q09Page1680At4041 : Lite.pack q09.test 4041 18 = true := by decide +kernel
theorem q09Page1680At4059 : Lite.pack q09.test 4059 18 = true := by decide +kernel
theorem q09Page1680At4077 : Lite.pack q09.test 4077 12 = true := by decide +kernel

theorem q09Page1680 : Lite.pack q09.test 3249 840 = true :=
  (Ladder.pair (f:=q09.test) (a:=3249) (b:=3825) (n:=576) (m:=264) rfl (Ladder.pair (f:=q09.test) (a:=3249) (b:=3537) (n:=288) (m:=288) rfl (Ladder.pair (f:=q09.test) (a:=3249) (b:=3393) (n:=144) (m:=144) rfl (Ladder.pair (f:=q09.test) (a:=3249) (b:=3321) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=3249) (b:=3285) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3249) (b:=3267) (n:=18) (m:=18) rfl q09Page1680At3249 q09Page1680At3267) (Ladder.pair (f:=q09.test) (a:=3285) (b:=3303) (n:=18) (m:=18) rfl q09Page1680At3285 q09Page1680At3303)) (Ladder.pair (f:=q09.test) (a:=3321) (b:=3357) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3321) (b:=3339) (n:=18) (m:=18) rfl q09Page1680At3321 q09Page1680At3339) (Ladder.pair (f:=q09.test) (a:=3357) (b:=3375) (n:=18) (m:=18) rfl q09Page1680At3357 q09Page1680At3375))) (Ladder.pair (f:=q09.test) (a:=3393) (b:=3465) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=3393) (b:=3429) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3393) (b:=3411) (n:=18) (m:=18) rfl q09Page1680At3393 q09Page1680At3411) (Ladder.pair (f:=q09.test) (a:=3429) (b:=3447) (n:=18) (m:=18) rfl q09Page1680At3429 q09Page1680At3447)) (Ladder.pair (f:=q09.test) (a:=3465) (b:=3501) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3465) (b:=3483) (n:=18) (m:=18) rfl q09Page1680At3465 q09Page1680At3483) (Ladder.pair (f:=q09.test) (a:=3501) (b:=3519) (n:=18) (m:=18) rfl q09Page1680At3501 q09Page1680At3519)))) (Ladder.pair (f:=q09.test) (a:=3537) (b:=3681) (n:=144) (m:=144) rfl (Ladder.pair (f:=q09.test) (a:=3537) (b:=3609) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=3537) (b:=3573) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3537) (b:=3555) (n:=18) (m:=18) rfl q09Page1680At3537 q09Page1680At3555) (Ladder.pair (f:=q09.test) (a:=3573) (b:=3591) (n:=18) (m:=18) rfl q09Page1680At3573 q09Page1680At3591)) (Ladder.pair (f:=q09.test) (a:=3609) (b:=3645) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3609) (b:=3627) (n:=18) (m:=18) rfl q09Page1680At3609 q09Page1680At3627) (Ladder.pair (f:=q09.test) (a:=3645) (b:=3663) (n:=18) (m:=18) rfl q09Page1680At3645 q09Page1680At3663))) (Ladder.pair (f:=q09.test) (a:=3681) (b:=3753) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=3681) (b:=3717) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3681) (b:=3699) (n:=18) (m:=18) rfl q09Page1680At3681 q09Page1680At3699) (Ladder.pair (f:=q09.test) (a:=3717) (b:=3735) (n:=18) (m:=18) rfl q09Page1680At3717 q09Page1680At3735)) (Ladder.pair (f:=q09.test) (a:=3753) (b:=3789) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3753) (b:=3771) (n:=18) (m:=18) rfl q09Page1680At3753 q09Page1680At3771) (Ladder.pair (f:=q09.test) (a:=3789) (b:=3807) (n:=18) (m:=18) rfl q09Page1680At3789 q09Page1680At3807))))) (Ladder.pair (f:=q09.test) (a:=3825) (b:=3969) (n:=144) (m:=120) rfl (Ladder.pair (f:=q09.test) (a:=3825) (b:=3897) (n:=72) (m:=72) rfl (Ladder.pair (f:=q09.test) (a:=3825) (b:=3861) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3825) (b:=3843) (n:=18) (m:=18) rfl q09Page1680At3825 q09Page1680At3843) (Ladder.pair (f:=q09.test) (a:=3861) (b:=3879) (n:=18) (m:=18) rfl q09Page1680At3861 q09Page1680At3879)) (Ladder.pair (f:=q09.test) (a:=3897) (b:=3933) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3897) (b:=3915) (n:=18) (m:=18) rfl q09Page1680At3897 q09Page1680At3915) (Ladder.pair (f:=q09.test) (a:=3933) (b:=3951) (n:=18) (m:=18) rfl q09Page1680At3933 q09Page1680At3951))) (Ladder.pair (f:=q09.test) (a:=3969) (b:=4041) (n:=72) (m:=48) rfl (Ladder.pair (f:=q09.test) (a:=3969) (b:=4005) (n:=36) (m:=36) rfl (Ladder.pair (f:=q09.test) (a:=3969) (b:=3987) (n:=18) (m:=18) rfl q09Page1680At3969 q09Page1680At3987) (Ladder.pair (f:=q09.test) (a:=4005) (b:=4023) (n:=18) (m:=18) rfl q09Page1680At4005 q09Page1680At4023)) (Ladder.pair (f:=q09.test) (a:=4041) (b:=4077) (n:=36) (m:=12) rfl (Ladder.pair (f:=q09.test) (a:=4041) (b:=4059) (n:=18) (m:=18) rfl q09Page1680At4041 q09Page1680At4059) q09Page1680At4077))))

#print axioms q09Page1680

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
