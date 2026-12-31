module
public import D37DeltaBloomSet03Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q03Page1680At3413 : Lite.pack q03.test 3413 18 = true := by decide +kernel
theorem q03Page1680At3431 : Lite.pack q03.test 3431 18 = true := by decide +kernel
theorem q03Page1680At3449 : Lite.pack q03.test 3449 18 = true := by decide +kernel
theorem q03Page1680At3467 : Lite.pack q03.test 3467 18 = true := by decide +kernel
theorem q03Page1680At3485 : Lite.pack q03.test 3485 18 = true := by decide +kernel
theorem q03Page1680At3503 : Lite.pack q03.test 3503 18 = true := by decide +kernel
theorem q03Page1680At3521 : Lite.pack q03.test 3521 18 = true := by decide +kernel
theorem q03Page1680At3539 : Lite.pack q03.test 3539 18 = true := by decide +kernel
theorem q03Page1680At3557 : Lite.pack q03.test 3557 18 = true := by decide +kernel
theorem q03Page1680At3575 : Lite.pack q03.test 3575 18 = true := by decide +kernel
theorem q03Page1680At3593 : Lite.pack q03.test 3593 18 = true := by decide +kernel
theorem q03Page1680At3611 : Lite.pack q03.test 3611 18 = true := by decide +kernel
theorem q03Page1680At3629 : Lite.pack q03.test 3629 18 = true := by decide +kernel
theorem q03Page1680At3647 : Lite.pack q03.test 3647 18 = true := by decide +kernel
theorem q03Page1680At3665 : Lite.pack q03.test 3665 18 = true := by decide +kernel
theorem q03Page1680At3683 : Lite.pack q03.test 3683 18 = true := by decide +kernel
theorem q03Page1680At3701 : Lite.pack q03.test 3701 18 = true := by decide +kernel
theorem q03Page1680At3719 : Lite.pack q03.test 3719 18 = true := by decide +kernel
theorem q03Page1680At3737 : Lite.pack q03.test 3737 18 = true := by decide +kernel
theorem q03Page1680At3755 : Lite.pack q03.test 3755 18 = true := by decide +kernel
theorem q03Page1680At3773 : Lite.pack q03.test 3773 18 = true := by decide +kernel
theorem q03Page1680At3791 : Lite.pack q03.test 3791 18 = true := by decide +kernel
theorem q03Page1680At3809 : Lite.pack q03.test 3809 18 = true := by decide +kernel
theorem q03Page1680At3827 : Lite.pack q03.test 3827 18 = true := by decide +kernel
theorem q03Page1680At3845 : Lite.pack q03.test 3845 18 = true := by decide +kernel
theorem q03Page1680At3863 : Lite.pack q03.test 3863 18 = true := by decide +kernel
theorem q03Page1680At3881 : Lite.pack q03.test 3881 18 = true := by decide +kernel
theorem q03Page1680At3899 : Lite.pack q03.test 3899 18 = true := by decide +kernel
theorem q03Page1680At3917 : Lite.pack q03.test 3917 18 = true := by decide +kernel
theorem q03Page1680At3935 : Lite.pack q03.test 3935 18 = true := by decide +kernel
theorem q03Page1680At3953 : Lite.pack q03.test 3953 18 = true := by decide +kernel
theorem q03Page1680At3971 : Lite.pack q03.test 3971 18 = true := by decide +kernel
theorem q03Page1680At3989 : Lite.pack q03.test 3989 18 = true := by decide +kernel
theorem q03Page1680At4007 : Lite.pack q03.test 4007 18 = true := by decide +kernel
theorem q03Page1680At4025 : Lite.pack q03.test 4025 18 = true := by decide +kernel
theorem q03Page1680At4043 : Lite.pack q03.test 4043 18 = true := by decide +kernel
theorem q03Page1680At4061 : Lite.pack q03.test 4061 18 = true := by decide +kernel
theorem q03Page1680At4079 : Lite.pack q03.test 4079 18 = true := by decide +kernel
theorem q03Page1680At4097 : Lite.pack q03.test 4097 18 = true := by decide +kernel
theorem q03Page1680At4115 : Lite.pack q03.test 4115 18 = true := by decide +kernel
theorem q03Page1680At4133 : Lite.pack q03.test 4133 18 = true := by decide +kernel
theorem q03Page1680At4151 : Lite.pack q03.test 4151 18 = true := by decide +kernel
theorem q03Page1680At4169 : Lite.pack q03.test 4169 18 = true := by decide +kernel
theorem q03Page1680At4187 : Lite.pack q03.test 4187 18 = true := by decide +kernel
theorem q03Page1680At4205 : Lite.pack q03.test 4205 18 = true := by decide +kernel
theorem q03Page1680At4223 : Lite.pack q03.test 4223 18 = true := by decide +kernel
theorem q03Page1680At4241 : Lite.pack q03.test 4241 12 = true := by decide +kernel

theorem q03Page1680 : Lite.pack q03.test 3413 840 = true :=
  (Ladder.pair (f:=q03.test) (a:=3413) (b:=3989) (n:=576) (m:=264) rfl (Ladder.pair (f:=q03.test) (a:=3413) (b:=3701) (n:=288) (m:=288) rfl (Ladder.pair (f:=q03.test) (a:=3413) (b:=3557) (n:=144) (m:=144) rfl (Ladder.pair (f:=q03.test) (a:=3413) (b:=3485) (n:=72) (m:=72) rfl (Ladder.pair (f:=q03.test) (a:=3413) (b:=3449) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=3413) (b:=3431) (n:=18) (m:=18) rfl q03Page1680At3413 q03Page1680At3431) (Ladder.pair (f:=q03.test) (a:=3449) (b:=3467) (n:=18) (m:=18) rfl q03Page1680At3449 q03Page1680At3467)) (Ladder.pair (f:=q03.test) (a:=3485) (b:=3521) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=3485) (b:=3503) (n:=18) (m:=18) rfl q03Page1680At3485 q03Page1680At3503) (Ladder.pair (f:=q03.test) (a:=3521) (b:=3539) (n:=18) (m:=18) rfl q03Page1680At3521 q03Page1680At3539))) (Ladder.pair (f:=q03.test) (a:=3557) (b:=3629) (n:=72) (m:=72) rfl (Ladder.pair (f:=q03.test) (a:=3557) (b:=3593) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=3557) (b:=3575) (n:=18) (m:=18) rfl q03Page1680At3557 q03Page1680At3575) (Ladder.pair (f:=q03.test) (a:=3593) (b:=3611) (n:=18) (m:=18) rfl q03Page1680At3593 q03Page1680At3611)) (Ladder.pair (f:=q03.test) (a:=3629) (b:=3665) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=3629) (b:=3647) (n:=18) (m:=18) rfl q03Page1680At3629 q03Page1680At3647) (Ladder.pair (f:=q03.test) (a:=3665) (b:=3683) (n:=18) (m:=18) rfl q03Page1680At3665 q03Page1680At3683)))) (Ladder.pair (f:=q03.test) (a:=3701) (b:=3845) (n:=144) (m:=144) rfl (Ladder.pair (f:=q03.test) (a:=3701) (b:=3773) (n:=72) (m:=72) rfl (Ladder.pair (f:=q03.test) (a:=3701) (b:=3737) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=3701) (b:=3719) (n:=18) (m:=18) rfl q03Page1680At3701 q03Page1680At3719) (Ladder.pair (f:=q03.test) (a:=3737) (b:=3755) (n:=18) (m:=18) rfl q03Page1680At3737 q03Page1680At3755)) (Ladder.pair (f:=q03.test) (a:=3773) (b:=3809) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=3773) (b:=3791) (n:=18) (m:=18) rfl q03Page1680At3773 q03Page1680At3791) (Ladder.pair (f:=q03.test) (a:=3809) (b:=3827) (n:=18) (m:=18) rfl q03Page1680At3809 q03Page1680At3827))) (Ladder.pair (f:=q03.test) (a:=3845) (b:=3917) (n:=72) (m:=72) rfl (Ladder.pair (f:=q03.test) (a:=3845) (b:=3881) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=3845) (b:=3863) (n:=18) (m:=18) rfl q03Page1680At3845 q03Page1680At3863) (Ladder.pair (f:=q03.test) (a:=3881) (b:=3899) (n:=18) (m:=18) rfl q03Page1680At3881 q03Page1680At3899)) (Ladder.pair (f:=q03.test) (a:=3917) (b:=3953) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=3917) (b:=3935) (n:=18) (m:=18) rfl q03Page1680At3917 q03Page1680At3935) (Ladder.pair (f:=q03.test) (a:=3953) (b:=3971) (n:=18) (m:=18) rfl q03Page1680At3953 q03Page1680At3971))))) (Ladder.pair (f:=q03.test) (a:=3989) (b:=4133) (n:=144) (m:=120) rfl (Ladder.pair (f:=q03.test) (a:=3989) (b:=4061) (n:=72) (m:=72) rfl (Ladder.pair (f:=q03.test) (a:=3989) (b:=4025) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=3989) (b:=4007) (n:=18) (m:=18) rfl q03Page1680At3989 q03Page1680At4007) (Ladder.pair (f:=q03.test) (a:=4025) (b:=4043) (n:=18) (m:=18) rfl q03Page1680At4025 q03Page1680At4043)) (Ladder.pair (f:=q03.test) (a:=4061) (b:=4097) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=4061) (b:=4079) (n:=18) (m:=18) rfl q03Page1680At4061 q03Page1680At4079) (Ladder.pair (f:=q03.test) (a:=4097) (b:=4115) (n:=18) (m:=18) rfl q03Page1680At4097 q03Page1680At4115))) (Ladder.pair (f:=q03.test) (a:=4133) (b:=4205) (n:=72) (m:=48) rfl (Ladder.pair (f:=q03.test) (a:=4133) (b:=4169) (n:=36) (m:=36) rfl (Ladder.pair (f:=q03.test) (a:=4133) (b:=4151) (n:=18) (m:=18) rfl q03Page1680At4133 q03Page1680At4151) (Ladder.pair (f:=q03.test) (a:=4169) (b:=4187) (n:=18) (m:=18) rfl q03Page1680At4169 q03Page1680At4187)) (Ladder.pair (f:=q03.test) (a:=4205) (b:=4241) (n:=36) (m:=12) rfl (Ladder.pair (f:=q03.test) (a:=4205) (b:=4223) (n:=18) (m:=18) rfl q03Page1680At4205 q03Page1680At4223) q03Page1680At4241))))

#print axioms q03Page1680

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
