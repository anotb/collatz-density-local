module
public import SpanHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E1680CoreAt3295 : Lite.pack row 3295 8 = true := by decide +kernel
theorem E1680CoreAt3303 : Lite.pack row 3303 8 = true := by decide +kernel
theorem E1680CoreAt3311 : Lite.pack row 3311 8 = true := by decide +kernel
theorem E1680CoreAt3319 : Lite.pack row 3319 8 = true := by decide +kernel
theorem E1680CoreAt3327 : Lite.pack row 3327 8 = true := by decide +kernel
theorem E1680CoreAt3335 : Lite.pack row 3335 8 = true := by decide +kernel
theorem E1680CoreAt3343 : Lite.pack row 3343 8 = true := by decide +kernel
theorem E1680CoreAt3351 : Lite.pack row 3351 8 = true := by decide +kernel
theorem E1680CoreAt3359 : Lite.pack row 3359 8 = true := by decide +kernel
theorem E1680CoreAt3367 : Lite.pack row 3367 8 = true := by decide +kernel
theorem E1680CoreAt3375 : Lite.pack row 3375 8 = true := by decide +kernel
theorem E1680CoreAt3383 : Lite.pack row 3383 8 = true := by decide +kernel
theorem E1680CoreAt3391 : Lite.pack row 3391 8 = true := by decide +kernel
theorem E1680CoreAt3399 : Lite.pack row 3399 8 = true := by decide +kernel
theorem E1680CoreAt3407 : Lite.pack row 3407 8 = true := by decide +kernel
theorem E1680CoreAt3415 : Lite.pack row 3415 8 = true := by decide +kernel
theorem E1680CoreAt3423 : Lite.pack row 3423 8 = true := by decide +kernel
theorem E1680CoreAt3431 : Lite.pack row 3431 8 = true := by decide +kernel
theorem E1680CoreAt3439 : Lite.pack row 3439 8 = true := by decide +kernel
theorem E1680CoreAt3447 : Lite.pack row 3447 8 = true := by decide +kernel
theorem E1680CoreAt3455 : Lite.pack row 3455 8 = true := by decide +kernel
theorem E1680CoreAt3463 : Lite.pack row 3463 8 = true := by decide +kernel
theorem E1680CoreAt3471 : Lite.pack row 3471 8 = true := by decide +kernel
theorem E1680CoreAt3479 : Lite.pack row 3479 8 = true := by decide +kernel
theorem E1680CoreAt3487 : Lite.pack row 3487 8 = true := by decide +kernel
theorem E1680CoreAt3495 : Lite.pack row 3495 8 = true := by decide +kernel
theorem E1680CoreAt3503 : Lite.pack row 3503 8 = true := by decide +kernel
theorem E1680CoreAt3511 : Lite.pack row 3511 8 = true := by decide +kernel
theorem E1680CoreAt3519 : Lite.pack row 3519 8 = true := by decide +kernel
theorem E1680CoreAt3527 : Lite.pack row 3527 8 = true := by decide +kernel
theorem E1680CoreAt3535 : Lite.pack row 3535 8 = true := by decide +kernel
theorem E1680CoreAt3543 : Lite.pack row 3543 8 = true := by decide +kernel
theorem E1680CoreAt3551 : Lite.pack row 3551 8 = true := by decide +kernel
theorem E1680CoreAt3559 : Lite.pack row 3559 8 = true := by decide +kernel
theorem E1680CoreAt3567 : Lite.pack row 3567 8 = true := by decide +kernel
theorem E1680CoreAt3575 : Lite.pack row 3575 8 = true := by decide +kernel
theorem E1680CoreAt3583 : Lite.pack row 3583 8 = true := by decide +kernel
theorem E1680CoreAt3591 : Lite.pack row 3591 8 = true := by decide +kernel
theorem E1680CoreAt3599 : Lite.pack row 3599 8 = true := by decide +kernel
theorem E1680CoreAt3607 : Lite.pack row 3607 8 = true := by decide +kernel
theorem E1680CoreAt3615 : Lite.pack row 3615 8 = true := by decide +kernel
theorem E1680CoreAt3623 : Lite.pack row 3623 8 = true := by decide +kernel
theorem E1680CoreAt3631 : Lite.pack row 3631 8 = true := by decide +kernel
theorem E1680CoreAt3639 : Lite.pack row 3639 8 = true := by decide +kernel
theorem E1680CoreAt3647 : Lite.pack row 3647 8 = true := by decide +kernel
theorem E1680CoreAt3655 : Lite.pack row 3655 8 = true := by decide +kernel
theorem E1680CoreAt3663 : Lite.pack row 3663 8 = true := by decide +kernel
theorem E1680CoreAt3671 : Lite.pack row 3671 8 = true := by decide +kernel
theorem E1680CoreAt3679 : Lite.pack row 3679 8 = true := by decide +kernel
theorem E1680CoreAt3687 : Lite.pack row 3687 8 = true := by decide +kernel
theorem E1680CoreAt3695 : Lite.pack row 3695 8 = true := by decide +kernel
theorem E1680CoreAt3703 : Lite.pack row 3703 8 = true := by decide +kernel
theorem E1680CoreAt3711 : Lite.pack row 3711 4 = true := by decide +kernel

theorem E1680Core : Lite.pack row 3295 420 = true :=
  (Ladder.pair (f:=row) (a:=3295) (b:=3503) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=3295) (b:=3399) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=3295) (b:=3343) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3295) (b:=3319) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3295) (b:=3303) (n:=8) (m:=16) rfl E1680CoreAt3295 (Ladder.pair (f:=row) (a:=3303) (b:=3311) (n:=8) (m:=8) rfl E1680CoreAt3303 E1680CoreAt3311)) (Ladder.pair (f:=row) (a:=3319) (b:=3327) (n:=8) (m:=16) rfl E1680CoreAt3319 (Ladder.pair (f:=row) (a:=3327) (b:=3335) (n:=8) (m:=8) rfl E1680CoreAt3327 E1680CoreAt3335))) (Ladder.pair (f:=row) (a:=3343) (b:=3367) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3343) (b:=3351) (n:=8) (m:=16) rfl E1680CoreAt3343 (Ladder.pair (f:=row) (a:=3351) (b:=3359) (n:=8) (m:=8) rfl E1680CoreAt3351 E1680CoreAt3359)) (Ladder.pair (f:=row) (a:=3367) (b:=3383) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3367) (b:=3375) (n:=8) (m:=8) rfl E1680CoreAt3367 E1680CoreAt3375) (Ladder.pair (f:=row) (a:=3383) (b:=3391) (n:=8) (m:=8) rfl E1680CoreAt3383 E1680CoreAt3391)))) (Ladder.pair (f:=row) (a:=3399) (b:=3447) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3399) (b:=3423) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3399) (b:=3407) (n:=8) (m:=16) rfl E1680CoreAt3399 (Ladder.pair (f:=row) (a:=3407) (b:=3415) (n:=8) (m:=8) rfl E1680CoreAt3407 E1680CoreAt3415)) (Ladder.pair (f:=row) (a:=3423) (b:=3431) (n:=8) (m:=16) rfl E1680CoreAt3423 (Ladder.pair (f:=row) (a:=3431) (b:=3439) (n:=8) (m:=8) rfl E1680CoreAt3431 E1680CoreAt3439))) (Ladder.pair (f:=row) (a:=3447) (b:=3471) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3447) (b:=3455) (n:=8) (m:=16) rfl E1680CoreAt3447 (Ladder.pair (f:=row) (a:=3455) (b:=3463) (n:=8) (m:=8) rfl E1680CoreAt3455 E1680CoreAt3463)) (Ladder.pair (f:=row) (a:=3471) (b:=3487) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3471) (b:=3479) (n:=8) (m:=8) rfl E1680CoreAt3471 E1680CoreAt3479) (Ladder.pair (f:=row) (a:=3487) (b:=3495) (n:=8) (m:=8) rfl E1680CoreAt3487 E1680CoreAt3495))))) (Ladder.pair (f:=row) (a:=3503) (b:=3607) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=3503) (b:=3551) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3503) (b:=3527) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3503) (b:=3511) (n:=8) (m:=16) rfl E1680CoreAt3503 (Ladder.pair (f:=row) (a:=3511) (b:=3519) (n:=8) (m:=8) rfl E1680CoreAt3511 E1680CoreAt3519)) (Ladder.pair (f:=row) (a:=3527) (b:=3535) (n:=8) (m:=16) rfl E1680CoreAt3527 (Ladder.pair (f:=row) (a:=3535) (b:=3543) (n:=8) (m:=8) rfl E1680CoreAt3535 E1680CoreAt3543))) (Ladder.pair (f:=row) (a:=3551) (b:=3575) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3551) (b:=3559) (n:=8) (m:=16) rfl E1680CoreAt3551 (Ladder.pair (f:=row) (a:=3559) (b:=3567) (n:=8) (m:=8) rfl E1680CoreAt3559 E1680CoreAt3567)) (Ladder.pair (f:=row) (a:=3575) (b:=3591) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3575) (b:=3583) (n:=8) (m:=8) rfl E1680CoreAt3575 E1680CoreAt3583) (Ladder.pair (f:=row) (a:=3591) (b:=3599) (n:=8) (m:=8) rfl E1680CoreAt3591 E1680CoreAt3599)))) (Ladder.pair (f:=row) (a:=3607) (b:=3663) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=3607) (b:=3631) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3607) (b:=3615) (n:=8) (m:=16) rfl E1680CoreAt3607 (Ladder.pair (f:=row) (a:=3615) (b:=3623) (n:=8) (m:=8) rfl E1680CoreAt3615 E1680CoreAt3623)) (Ladder.pair (f:=row) (a:=3631) (b:=3647) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3631) (b:=3639) (n:=8) (m:=8) rfl E1680CoreAt3631 E1680CoreAt3639) (Ladder.pair (f:=row) (a:=3647) (b:=3655) (n:=8) (m:=8) rfl E1680CoreAt3647 E1680CoreAt3655))) (Ladder.pair (f:=row) (a:=3663) (b:=3687) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=3663) (b:=3671) (n:=8) (m:=16) rfl E1680CoreAt3663 (Ladder.pair (f:=row) (a:=3671) (b:=3679) (n:=8) (m:=8) rfl E1680CoreAt3671 E1680CoreAt3679)) (Ladder.pair (f:=row) (a:=3687) (b:=3703) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=3687) (b:=3695) (n:=8) (m:=8) rfl E1680CoreAt3687 E1680CoreAt3695) (Ladder.pair (f:=row) (a:=3703) (b:=3711) (n:=8) (m:=4) rfl E1680CoreAt3703 E1680CoreAt3711))))))

#print axioms E1680Core
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
