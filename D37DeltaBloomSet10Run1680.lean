module
public import D37DeltaBloomSet10Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q10Page1680At3203 : Lite.pack q10.test 3203 18 = true := by decide +kernel
theorem q10Page1680At3221 : Lite.pack q10.test 3221 18 = true := by decide +kernel
theorem q10Page1680At3239 : Lite.pack q10.test 3239 18 = true := by decide +kernel
theorem q10Page1680At3257 : Lite.pack q10.test 3257 18 = true := by decide +kernel
theorem q10Page1680At3275 : Lite.pack q10.test 3275 18 = true := by decide +kernel
theorem q10Page1680At3293 : Lite.pack q10.test 3293 18 = true := by decide +kernel
theorem q10Page1680At3311 : Lite.pack q10.test 3311 18 = true := by decide +kernel
theorem q10Page1680At3329 : Lite.pack q10.test 3329 18 = true := by decide +kernel
theorem q10Page1680At3347 : Lite.pack q10.test 3347 18 = true := by decide +kernel
theorem q10Page1680At3365 : Lite.pack q10.test 3365 18 = true := by decide +kernel
theorem q10Page1680At3383 : Lite.pack q10.test 3383 18 = true := by decide +kernel
theorem q10Page1680At3401 : Lite.pack q10.test 3401 18 = true := by decide +kernel
theorem q10Page1680At3419 : Lite.pack q10.test 3419 18 = true := by decide +kernel
theorem q10Page1680At3437 : Lite.pack q10.test 3437 18 = true := by decide +kernel
theorem q10Page1680At3455 : Lite.pack q10.test 3455 18 = true := by decide +kernel
theorem q10Page1680At3473 : Lite.pack q10.test 3473 18 = true := by decide +kernel
theorem q10Page1680At3491 : Lite.pack q10.test 3491 18 = true := by decide +kernel
theorem q10Page1680At3509 : Lite.pack q10.test 3509 18 = true := by decide +kernel
theorem q10Page1680At3527 : Lite.pack q10.test 3527 18 = true := by decide +kernel
theorem q10Page1680At3545 : Lite.pack q10.test 3545 18 = true := by decide +kernel
theorem q10Page1680At3563 : Lite.pack q10.test 3563 18 = true := by decide +kernel
theorem q10Page1680At3581 : Lite.pack q10.test 3581 18 = true := by decide +kernel
theorem q10Page1680At3599 : Lite.pack q10.test 3599 18 = true := by decide +kernel
theorem q10Page1680At3617 : Lite.pack q10.test 3617 18 = true := by decide +kernel
theorem q10Page1680At3635 : Lite.pack q10.test 3635 18 = true := by decide +kernel
theorem q10Page1680At3653 : Lite.pack q10.test 3653 18 = true := by decide +kernel
theorem q10Page1680At3671 : Lite.pack q10.test 3671 18 = true := by decide +kernel
theorem q10Page1680At3689 : Lite.pack q10.test 3689 18 = true := by decide +kernel
theorem q10Page1680At3707 : Lite.pack q10.test 3707 18 = true := by decide +kernel
theorem q10Page1680At3725 : Lite.pack q10.test 3725 18 = true := by decide +kernel
theorem q10Page1680At3743 : Lite.pack q10.test 3743 18 = true := by decide +kernel
theorem q10Page1680At3761 : Lite.pack q10.test 3761 18 = true := by decide +kernel
theorem q10Page1680At3779 : Lite.pack q10.test 3779 18 = true := by decide +kernel
theorem q10Page1680At3797 : Lite.pack q10.test 3797 18 = true := by decide +kernel
theorem q10Page1680At3815 : Lite.pack q10.test 3815 18 = true := by decide +kernel
theorem q10Page1680At3833 : Lite.pack q10.test 3833 18 = true := by decide +kernel
theorem q10Page1680At3851 : Lite.pack q10.test 3851 18 = true := by decide +kernel
theorem q10Page1680At3869 : Lite.pack q10.test 3869 18 = true := by decide +kernel
theorem q10Page1680At3887 : Lite.pack q10.test 3887 18 = true := by decide +kernel
theorem q10Page1680At3905 : Lite.pack q10.test 3905 18 = true := by decide +kernel
theorem q10Page1680At3923 : Lite.pack q10.test 3923 18 = true := by decide +kernel
theorem q10Page1680At3941 : Lite.pack q10.test 3941 18 = true := by decide +kernel
theorem q10Page1680At3959 : Lite.pack q10.test 3959 18 = true := by decide +kernel
theorem q10Page1680At3977 : Lite.pack q10.test 3977 18 = true := by decide +kernel
theorem q10Page1680At3995 : Lite.pack q10.test 3995 18 = true := by decide +kernel
theorem q10Page1680At4013 : Lite.pack q10.test 4013 18 = true := by decide +kernel
theorem q10Page1680At4031 : Lite.pack q10.test 4031 12 = true := by decide +kernel

theorem q10Page1680 : Lite.pack q10.test 3203 840 = true :=
  (Ladder.pair (f:=q10.test) (a:=3203) (b:=3779) (n:=576) (m:=264) rfl (Ladder.pair (f:=q10.test) (a:=3203) (b:=3491) (n:=288) (m:=288) rfl (Ladder.pair (f:=q10.test) (a:=3203) (b:=3347) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=3203) (b:=3275) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=3203) (b:=3239) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3203) (b:=3221) (n:=18) (m:=18) rfl q10Page1680At3203 q10Page1680At3221) (Ladder.pair (f:=q10.test) (a:=3239) (b:=3257) (n:=18) (m:=18) rfl q10Page1680At3239 q10Page1680At3257)) (Ladder.pair (f:=q10.test) (a:=3275) (b:=3311) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3275) (b:=3293) (n:=18) (m:=18) rfl q10Page1680At3275 q10Page1680At3293) (Ladder.pair (f:=q10.test) (a:=3311) (b:=3329) (n:=18) (m:=18) rfl q10Page1680At3311 q10Page1680At3329))) (Ladder.pair (f:=q10.test) (a:=3347) (b:=3419) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=3347) (b:=3383) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3347) (b:=3365) (n:=18) (m:=18) rfl q10Page1680At3347 q10Page1680At3365) (Ladder.pair (f:=q10.test) (a:=3383) (b:=3401) (n:=18) (m:=18) rfl q10Page1680At3383 q10Page1680At3401)) (Ladder.pair (f:=q10.test) (a:=3419) (b:=3455) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3419) (b:=3437) (n:=18) (m:=18) rfl q10Page1680At3419 q10Page1680At3437) (Ladder.pair (f:=q10.test) (a:=3455) (b:=3473) (n:=18) (m:=18) rfl q10Page1680At3455 q10Page1680At3473)))) (Ladder.pair (f:=q10.test) (a:=3491) (b:=3635) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=3491) (b:=3563) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=3491) (b:=3527) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3491) (b:=3509) (n:=18) (m:=18) rfl q10Page1680At3491 q10Page1680At3509) (Ladder.pair (f:=q10.test) (a:=3527) (b:=3545) (n:=18) (m:=18) rfl q10Page1680At3527 q10Page1680At3545)) (Ladder.pair (f:=q10.test) (a:=3563) (b:=3599) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3563) (b:=3581) (n:=18) (m:=18) rfl q10Page1680At3563 q10Page1680At3581) (Ladder.pair (f:=q10.test) (a:=3599) (b:=3617) (n:=18) (m:=18) rfl q10Page1680At3599 q10Page1680At3617))) (Ladder.pair (f:=q10.test) (a:=3635) (b:=3707) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=3635) (b:=3671) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3635) (b:=3653) (n:=18) (m:=18) rfl q10Page1680At3635 q10Page1680At3653) (Ladder.pair (f:=q10.test) (a:=3671) (b:=3689) (n:=18) (m:=18) rfl q10Page1680At3671 q10Page1680At3689)) (Ladder.pair (f:=q10.test) (a:=3707) (b:=3743) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3707) (b:=3725) (n:=18) (m:=18) rfl q10Page1680At3707 q10Page1680At3725) (Ladder.pair (f:=q10.test) (a:=3743) (b:=3761) (n:=18) (m:=18) rfl q10Page1680At3743 q10Page1680At3761))))) (Ladder.pair (f:=q10.test) (a:=3779) (b:=3923) (n:=144) (m:=120) rfl (Ladder.pair (f:=q10.test) (a:=3779) (b:=3851) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=3779) (b:=3815) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3779) (b:=3797) (n:=18) (m:=18) rfl q10Page1680At3779 q10Page1680At3797) (Ladder.pair (f:=q10.test) (a:=3815) (b:=3833) (n:=18) (m:=18) rfl q10Page1680At3815 q10Page1680At3833)) (Ladder.pair (f:=q10.test) (a:=3851) (b:=3887) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3851) (b:=3869) (n:=18) (m:=18) rfl q10Page1680At3851 q10Page1680At3869) (Ladder.pair (f:=q10.test) (a:=3887) (b:=3905) (n:=18) (m:=18) rfl q10Page1680At3887 q10Page1680At3905))) (Ladder.pair (f:=q10.test) (a:=3923) (b:=3995) (n:=72) (m:=48) rfl (Ladder.pair (f:=q10.test) (a:=3923) (b:=3959) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=3923) (b:=3941) (n:=18) (m:=18) rfl q10Page1680At3923 q10Page1680At3941) (Ladder.pair (f:=q10.test) (a:=3959) (b:=3977) (n:=18) (m:=18) rfl q10Page1680At3959 q10Page1680At3977)) (Ladder.pair (f:=q10.test) (a:=3995) (b:=4031) (n:=36) (m:=12) rfl (Ladder.pair (f:=q10.test) (a:=3995) (b:=4013) (n:=18) (m:=18) rfl q10Page1680At3995 q10Page1680At4013) q10Page1680At4031))))

#print axioms q10Page1680

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
