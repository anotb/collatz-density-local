module
public import D37DeltaBloomSet13Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q13Page1680At3097 : Lite.pack q13.test 3097 18 = true := by decide +kernel
theorem q13Page1680At3115 : Lite.pack q13.test 3115 18 = true := by decide +kernel
theorem q13Page1680At3133 : Lite.pack q13.test 3133 18 = true := by decide +kernel
theorem q13Page1680At3151 : Lite.pack q13.test 3151 18 = true := by decide +kernel
theorem q13Page1680At3169 : Lite.pack q13.test 3169 18 = true := by decide +kernel
theorem q13Page1680At3187 : Lite.pack q13.test 3187 18 = true := by decide +kernel
theorem q13Page1680At3205 : Lite.pack q13.test 3205 18 = true := by decide +kernel
theorem q13Page1680At3223 : Lite.pack q13.test 3223 18 = true := by decide +kernel
theorem q13Page1680At3241 : Lite.pack q13.test 3241 18 = true := by decide +kernel
theorem q13Page1680At3259 : Lite.pack q13.test 3259 18 = true := by decide +kernel
theorem q13Page1680At3277 : Lite.pack q13.test 3277 18 = true := by decide +kernel
theorem q13Page1680At3295 : Lite.pack q13.test 3295 18 = true := by decide +kernel
theorem q13Page1680At3313 : Lite.pack q13.test 3313 18 = true := by decide +kernel
theorem q13Page1680At3331 : Lite.pack q13.test 3331 18 = true := by decide +kernel
theorem q13Page1680At3349 : Lite.pack q13.test 3349 18 = true := by decide +kernel
theorem q13Page1680At3367 : Lite.pack q13.test 3367 18 = true := by decide +kernel
theorem q13Page1680At3385 : Lite.pack q13.test 3385 18 = true := by decide +kernel
theorem q13Page1680At3403 : Lite.pack q13.test 3403 18 = true := by decide +kernel
theorem q13Page1680At3421 : Lite.pack q13.test 3421 18 = true := by decide +kernel
theorem q13Page1680At3439 : Lite.pack q13.test 3439 18 = true := by decide +kernel
theorem q13Page1680At3457 : Lite.pack q13.test 3457 18 = true := by decide +kernel
theorem q13Page1680At3475 : Lite.pack q13.test 3475 18 = true := by decide +kernel
theorem q13Page1680At3493 : Lite.pack q13.test 3493 18 = true := by decide +kernel
theorem q13Page1680At3511 : Lite.pack q13.test 3511 18 = true := by decide +kernel
theorem q13Page1680At3529 : Lite.pack q13.test 3529 18 = true := by decide +kernel
theorem q13Page1680At3547 : Lite.pack q13.test 3547 18 = true := by decide +kernel
theorem q13Page1680At3565 : Lite.pack q13.test 3565 18 = true := by decide +kernel
theorem q13Page1680At3583 : Lite.pack q13.test 3583 18 = true := by decide +kernel
theorem q13Page1680At3601 : Lite.pack q13.test 3601 18 = true := by decide +kernel
theorem q13Page1680At3619 : Lite.pack q13.test 3619 18 = true := by decide +kernel
theorem q13Page1680At3637 : Lite.pack q13.test 3637 18 = true := by decide +kernel
theorem q13Page1680At3655 : Lite.pack q13.test 3655 18 = true := by decide +kernel
theorem q13Page1680At3673 : Lite.pack q13.test 3673 18 = true := by decide +kernel
theorem q13Page1680At3691 : Lite.pack q13.test 3691 18 = true := by decide +kernel
theorem q13Page1680At3709 : Lite.pack q13.test 3709 18 = true := by decide +kernel
theorem q13Page1680At3727 : Lite.pack q13.test 3727 18 = true := by decide +kernel
theorem q13Page1680At3745 : Lite.pack q13.test 3745 18 = true := by decide +kernel
theorem q13Page1680At3763 : Lite.pack q13.test 3763 18 = true := by decide +kernel
theorem q13Page1680At3781 : Lite.pack q13.test 3781 18 = true := by decide +kernel
theorem q13Page1680At3799 : Lite.pack q13.test 3799 18 = true := by decide +kernel
theorem q13Page1680At3817 : Lite.pack q13.test 3817 18 = true := by decide +kernel
theorem q13Page1680At3835 : Lite.pack q13.test 3835 18 = true := by decide +kernel
theorem q13Page1680At3853 : Lite.pack q13.test 3853 18 = true := by decide +kernel
theorem q13Page1680At3871 : Lite.pack q13.test 3871 18 = true := by decide +kernel
theorem q13Page1680At3889 : Lite.pack q13.test 3889 18 = true := by decide +kernel
theorem q13Page1680At3907 : Lite.pack q13.test 3907 18 = true := by decide +kernel
theorem q13Page1680At3925 : Lite.pack q13.test 3925 12 = true := by decide +kernel

theorem q13Page1680 : Lite.pack q13.test 3097 840 = true :=
  (Ladder.pair (f:=q13.test) (a:=3097) (b:=3673) (n:=576) (m:=264) rfl (Ladder.pair (f:=q13.test) (a:=3097) (b:=3385) (n:=288) (m:=288) rfl (Ladder.pair (f:=q13.test) (a:=3097) (b:=3241) (n:=144) (m:=144) rfl (Ladder.pair (f:=q13.test) (a:=3097) (b:=3169) (n:=72) (m:=72) rfl (Ladder.pair (f:=q13.test) (a:=3097) (b:=3133) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3097) (b:=3115) (n:=18) (m:=18) rfl q13Page1680At3097 q13Page1680At3115) (Ladder.pair (f:=q13.test) (a:=3133) (b:=3151) (n:=18) (m:=18) rfl q13Page1680At3133 q13Page1680At3151)) (Ladder.pair (f:=q13.test) (a:=3169) (b:=3205) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3169) (b:=3187) (n:=18) (m:=18) rfl q13Page1680At3169 q13Page1680At3187) (Ladder.pair (f:=q13.test) (a:=3205) (b:=3223) (n:=18) (m:=18) rfl q13Page1680At3205 q13Page1680At3223))) (Ladder.pair (f:=q13.test) (a:=3241) (b:=3313) (n:=72) (m:=72) rfl (Ladder.pair (f:=q13.test) (a:=3241) (b:=3277) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3241) (b:=3259) (n:=18) (m:=18) rfl q13Page1680At3241 q13Page1680At3259) (Ladder.pair (f:=q13.test) (a:=3277) (b:=3295) (n:=18) (m:=18) rfl q13Page1680At3277 q13Page1680At3295)) (Ladder.pair (f:=q13.test) (a:=3313) (b:=3349) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3313) (b:=3331) (n:=18) (m:=18) rfl q13Page1680At3313 q13Page1680At3331) (Ladder.pair (f:=q13.test) (a:=3349) (b:=3367) (n:=18) (m:=18) rfl q13Page1680At3349 q13Page1680At3367)))) (Ladder.pair (f:=q13.test) (a:=3385) (b:=3529) (n:=144) (m:=144) rfl (Ladder.pair (f:=q13.test) (a:=3385) (b:=3457) (n:=72) (m:=72) rfl (Ladder.pair (f:=q13.test) (a:=3385) (b:=3421) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3385) (b:=3403) (n:=18) (m:=18) rfl q13Page1680At3385 q13Page1680At3403) (Ladder.pair (f:=q13.test) (a:=3421) (b:=3439) (n:=18) (m:=18) rfl q13Page1680At3421 q13Page1680At3439)) (Ladder.pair (f:=q13.test) (a:=3457) (b:=3493) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3457) (b:=3475) (n:=18) (m:=18) rfl q13Page1680At3457 q13Page1680At3475) (Ladder.pair (f:=q13.test) (a:=3493) (b:=3511) (n:=18) (m:=18) rfl q13Page1680At3493 q13Page1680At3511))) (Ladder.pair (f:=q13.test) (a:=3529) (b:=3601) (n:=72) (m:=72) rfl (Ladder.pair (f:=q13.test) (a:=3529) (b:=3565) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3529) (b:=3547) (n:=18) (m:=18) rfl q13Page1680At3529 q13Page1680At3547) (Ladder.pair (f:=q13.test) (a:=3565) (b:=3583) (n:=18) (m:=18) rfl q13Page1680At3565 q13Page1680At3583)) (Ladder.pair (f:=q13.test) (a:=3601) (b:=3637) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3601) (b:=3619) (n:=18) (m:=18) rfl q13Page1680At3601 q13Page1680At3619) (Ladder.pair (f:=q13.test) (a:=3637) (b:=3655) (n:=18) (m:=18) rfl q13Page1680At3637 q13Page1680At3655))))) (Ladder.pair (f:=q13.test) (a:=3673) (b:=3817) (n:=144) (m:=120) rfl (Ladder.pair (f:=q13.test) (a:=3673) (b:=3745) (n:=72) (m:=72) rfl (Ladder.pair (f:=q13.test) (a:=3673) (b:=3709) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3673) (b:=3691) (n:=18) (m:=18) rfl q13Page1680At3673 q13Page1680At3691) (Ladder.pair (f:=q13.test) (a:=3709) (b:=3727) (n:=18) (m:=18) rfl q13Page1680At3709 q13Page1680At3727)) (Ladder.pair (f:=q13.test) (a:=3745) (b:=3781) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3745) (b:=3763) (n:=18) (m:=18) rfl q13Page1680At3745 q13Page1680At3763) (Ladder.pair (f:=q13.test) (a:=3781) (b:=3799) (n:=18) (m:=18) rfl q13Page1680At3781 q13Page1680At3799))) (Ladder.pair (f:=q13.test) (a:=3817) (b:=3889) (n:=72) (m:=48) rfl (Ladder.pair (f:=q13.test) (a:=3817) (b:=3853) (n:=36) (m:=36) rfl (Ladder.pair (f:=q13.test) (a:=3817) (b:=3835) (n:=18) (m:=18) rfl q13Page1680At3817 q13Page1680At3835) (Ladder.pair (f:=q13.test) (a:=3853) (b:=3871) (n:=18) (m:=18) rfl q13Page1680At3853 q13Page1680At3871)) (Ladder.pair (f:=q13.test) (a:=3889) (b:=3925) (n:=36) (m:=12) rfl (Ladder.pair (f:=q13.test) (a:=3889) (b:=3907) (n:=18) (m:=18) rfl q13Page1680At3889 q13Page1680At3907) q13Page1680At3925))))

#print axioms q13Page1680

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
