module
public import D37DeltaBloomSet05Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q05Page1680At3367 : Lite.pack q05.test 3367 18 = true := by decide +kernel
theorem q05Page1680At3385 : Lite.pack q05.test 3385 18 = true := by decide +kernel
theorem q05Page1680At3403 : Lite.pack q05.test 3403 18 = true := by decide +kernel
theorem q05Page1680At3421 : Lite.pack q05.test 3421 18 = true := by decide +kernel
theorem q05Page1680At3439 : Lite.pack q05.test 3439 18 = true := by decide +kernel
theorem q05Page1680At3457 : Lite.pack q05.test 3457 18 = true := by decide +kernel
theorem q05Page1680At3475 : Lite.pack q05.test 3475 18 = true := by decide +kernel
theorem q05Page1680At3493 : Lite.pack q05.test 3493 18 = true := by decide +kernel
theorem q05Page1680At3511 : Lite.pack q05.test 3511 18 = true := by decide +kernel
theorem q05Page1680At3529 : Lite.pack q05.test 3529 18 = true := by decide +kernel
theorem q05Page1680At3547 : Lite.pack q05.test 3547 18 = true := by decide +kernel
theorem q05Page1680At3565 : Lite.pack q05.test 3565 18 = true := by decide +kernel
theorem q05Page1680At3583 : Lite.pack q05.test 3583 18 = true := by decide +kernel
theorem q05Page1680At3601 : Lite.pack q05.test 3601 18 = true := by decide +kernel
theorem q05Page1680At3619 : Lite.pack q05.test 3619 18 = true := by decide +kernel
theorem q05Page1680At3637 : Lite.pack q05.test 3637 18 = true := by decide +kernel
theorem q05Page1680At3655 : Lite.pack q05.test 3655 18 = true := by decide +kernel
theorem q05Page1680At3673 : Lite.pack q05.test 3673 18 = true := by decide +kernel
theorem q05Page1680At3691 : Lite.pack q05.test 3691 18 = true := by decide +kernel
theorem q05Page1680At3709 : Lite.pack q05.test 3709 18 = true := by decide +kernel
theorem q05Page1680At3727 : Lite.pack q05.test 3727 18 = true := by decide +kernel
theorem q05Page1680At3745 : Lite.pack q05.test 3745 18 = true := by decide +kernel
theorem q05Page1680At3763 : Lite.pack q05.test 3763 18 = true := by decide +kernel
theorem q05Page1680At3781 : Lite.pack q05.test 3781 18 = true := by decide +kernel
theorem q05Page1680At3799 : Lite.pack q05.test 3799 18 = true := by decide +kernel
theorem q05Page1680At3817 : Lite.pack q05.test 3817 18 = true := by decide +kernel
theorem q05Page1680At3835 : Lite.pack q05.test 3835 18 = true := by decide +kernel
theorem q05Page1680At3853 : Lite.pack q05.test 3853 18 = true := by decide +kernel
theorem q05Page1680At3871 : Lite.pack q05.test 3871 18 = true := by decide +kernel
theorem q05Page1680At3889 : Lite.pack q05.test 3889 18 = true := by decide +kernel
theorem q05Page1680At3907 : Lite.pack q05.test 3907 18 = true := by decide +kernel
theorem q05Page1680At3925 : Lite.pack q05.test 3925 18 = true := by decide +kernel
theorem q05Page1680At3943 : Lite.pack q05.test 3943 18 = true := by decide +kernel
theorem q05Page1680At3961 : Lite.pack q05.test 3961 18 = true := by decide +kernel
theorem q05Page1680At3979 : Lite.pack q05.test 3979 18 = true := by decide +kernel
theorem q05Page1680At3997 : Lite.pack q05.test 3997 18 = true := by decide +kernel
theorem q05Page1680At4015 : Lite.pack q05.test 4015 18 = true := by decide +kernel
theorem q05Page1680At4033 : Lite.pack q05.test 4033 18 = true := by decide +kernel
theorem q05Page1680At4051 : Lite.pack q05.test 4051 18 = true := by decide +kernel
theorem q05Page1680At4069 : Lite.pack q05.test 4069 18 = true := by decide +kernel
theorem q05Page1680At4087 : Lite.pack q05.test 4087 18 = true := by decide +kernel
theorem q05Page1680At4105 : Lite.pack q05.test 4105 18 = true := by decide +kernel
theorem q05Page1680At4123 : Lite.pack q05.test 4123 18 = true := by decide +kernel
theorem q05Page1680At4141 : Lite.pack q05.test 4141 18 = true := by decide +kernel
theorem q05Page1680At4159 : Lite.pack q05.test 4159 18 = true := by decide +kernel
theorem q05Page1680At4177 : Lite.pack q05.test 4177 18 = true := by decide +kernel
theorem q05Page1680At4195 : Lite.pack q05.test 4195 12 = true := by decide +kernel

theorem q05Page1680 : Lite.pack q05.test 3367 840 = true :=
  (Ladder.pair (f:=q05.test) (a:=3367) (b:=3943) (n:=576) (m:=264) rfl (Ladder.pair (f:=q05.test) (a:=3367) (b:=3655) (n:=288) (m:=288) rfl (Ladder.pair (f:=q05.test) (a:=3367) (b:=3511) (n:=144) (m:=144) rfl (Ladder.pair (f:=q05.test) (a:=3367) (b:=3439) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=3367) (b:=3403) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=3367) (b:=3385) (n:=18) (m:=18) rfl q05Page1680At3367 q05Page1680At3385) (Ladder.pair (f:=q05.test) (a:=3403) (b:=3421) (n:=18) (m:=18) rfl q05Page1680At3403 q05Page1680At3421)) (Ladder.pair (f:=q05.test) (a:=3439) (b:=3475) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=3439) (b:=3457) (n:=18) (m:=18) rfl q05Page1680At3439 q05Page1680At3457) (Ladder.pair (f:=q05.test) (a:=3475) (b:=3493) (n:=18) (m:=18) rfl q05Page1680At3475 q05Page1680At3493))) (Ladder.pair (f:=q05.test) (a:=3511) (b:=3583) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=3511) (b:=3547) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=3511) (b:=3529) (n:=18) (m:=18) rfl q05Page1680At3511 q05Page1680At3529) (Ladder.pair (f:=q05.test) (a:=3547) (b:=3565) (n:=18) (m:=18) rfl q05Page1680At3547 q05Page1680At3565)) (Ladder.pair (f:=q05.test) (a:=3583) (b:=3619) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=3583) (b:=3601) (n:=18) (m:=18) rfl q05Page1680At3583 q05Page1680At3601) (Ladder.pair (f:=q05.test) (a:=3619) (b:=3637) (n:=18) (m:=18) rfl q05Page1680At3619 q05Page1680At3637)))) (Ladder.pair (f:=q05.test) (a:=3655) (b:=3799) (n:=144) (m:=144) rfl (Ladder.pair (f:=q05.test) (a:=3655) (b:=3727) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=3655) (b:=3691) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=3655) (b:=3673) (n:=18) (m:=18) rfl q05Page1680At3655 q05Page1680At3673) (Ladder.pair (f:=q05.test) (a:=3691) (b:=3709) (n:=18) (m:=18) rfl q05Page1680At3691 q05Page1680At3709)) (Ladder.pair (f:=q05.test) (a:=3727) (b:=3763) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=3727) (b:=3745) (n:=18) (m:=18) rfl q05Page1680At3727 q05Page1680At3745) (Ladder.pair (f:=q05.test) (a:=3763) (b:=3781) (n:=18) (m:=18) rfl q05Page1680At3763 q05Page1680At3781))) (Ladder.pair (f:=q05.test) (a:=3799) (b:=3871) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=3799) (b:=3835) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=3799) (b:=3817) (n:=18) (m:=18) rfl q05Page1680At3799 q05Page1680At3817) (Ladder.pair (f:=q05.test) (a:=3835) (b:=3853) (n:=18) (m:=18) rfl q05Page1680At3835 q05Page1680At3853)) (Ladder.pair (f:=q05.test) (a:=3871) (b:=3907) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=3871) (b:=3889) (n:=18) (m:=18) rfl q05Page1680At3871 q05Page1680At3889) (Ladder.pair (f:=q05.test) (a:=3907) (b:=3925) (n:=18) (m:=18) rfl q05Page1680At3907 q05Page1680At3925))))) (Ladder.pair (f:=q05.test) (a:=3943) (b:=4087) (n:=144) (m:=120) rfl (Ladder.pair (f:=q05.test) (a:=3943) (b:=4015) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=3943) (b:=3979) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=3943) (b:=3961) (n:=18) (m:=18) rfl q05Page1680At3943 q05Page1680At3961) (Ladder.pair (f:=q05.test) (a:=3979) (b:=3997) (n:=18) (m:=18) rfl q05Page1680At3979 q05Page1680At3997)) (Ladder.pair (f:=q05.test) (a:=4015) (b:=4051) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=4015) (b:=4033) (n:=18) (m:=18) rfl q05Page1680At4015 q05Page1680At4033) (Ladder.pair (f:=q05.test) (a:=4051) (b:=4069) (n:=18) (m:=18) rfl q05Page1680At4051 q05Page1680At4069))) (Ladder.pair (f:=q05.test) (a:=4087) (b:=4159) (n:=72) (m:=48) rfl (Ladder.pair (f:=q05.test) (a:=4087) (b:=4123) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=4087) (b:=4105) (n:=18) (m:=18) rfl q05Page1680At4087 q05Page1680At4105) (Ladder.pair (f:=q05.test) (a:=4123) (b:=4141) (n:=18) (m:=18) rfl q05Page1680At4123 q05Page1680At4141)) (Ladder.pair (f:=q05.test) (a:=4159) (b:=4195) (n:=36) (m:=12) rfl (Ladder.pair (f:=q05.test) (a:=4159) (b:=4177) (n:=18) (m:=18) rfl q05Page1680At4159 q05Page1680At4177) q05Page1680At4195))))

#print axioms q05Page1680

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
