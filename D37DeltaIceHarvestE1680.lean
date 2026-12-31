module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E1680CoreAt3281 : Lite.pack row 3281 8 = true := by decide +kernel
theorem E1680CoreAt3289 : Lite.pack row 3289 8 = true := by decide +kernel
theorem E1680CoreAt3297 : Lite.pack row 3297 8 = true := by decide +kernel
theorem E1680CoreAt3305 : Lite.pack row 3305 8 = true := by decide +kernel
theorem E1680CoreAt3313 : Lite.pack row 3313 8 = true := by decide +kernel
theorem E1680CoreAt3321 : Lite.pack row 3321 8 = true := by decide +kernel
theorem E1680CoreAt3329 : Lite.pack row 3329 8 = true := by decide +kernel
theorem E1680CoreAt3337 : Lite.pack row 3337 8 = true := by decide +kernel
theorem E1680CoreAt3345 : Lite.pack row 3345 8 = true := by decide +kernel
theorem E1680CoreAt3353 : Lite.pack row 3353 8 = true := by decide +kernel
theorem E1680CoreAt3361 : Lite.pack row 3361 8 = true := by decide +kernel
theorem E1680CoreAt3369 : Lite.pack row 3369 8 = true := by decide +kernel
theorem E1680CoreAt3377 : Lite.pack row 3377 8 = true := by decide +kernel
theorem E1680CoreAt3385 : Lite.pack row 3385 8 = true := by decide +kernel
theorem E1680CoreAt3393 : Lite.pack row 3393 8 = true := by decide +kernel
theorem E1680CoreAt3401 : Lite.pack row 3401 8 = true := by decide +kernel
theorem E1680CoreAt3409 : Lite.pack row 3409 8 = true := by decide +kernel
theorem E1680CoreAt3417 : Lite.pack row 3417 8 = true := by decide +kernel
theorem E1680CoreAt3425 : Lite.pack row 3425 8 = true := by decide +kernel
theorem E1680CoreAt3433 : Lite.pack row 3433 8 = true := by decide +kernel
theorem E1680CoreAt3441 : Lite.pack row 3441 8 = true := by decide +kernel
theorem E1680CoreAt3449 : Lite.pack row 3449 8 = true := by decide +kernel
theorem E1680CoreAt3457 : Lite.pack row 3457 8 = true := by decide +kernel
theorem E1680CoreAt3465 : Lite.pack row 3465 8 = true := by decide +kernel
theorem E1680CoreAt3473 : Lite.pack row 3473 8 = true := by decide +kernel
theorem E1680CoreAt3481 : Lite.pack row 3481 8 = true := by decide +kernel
theorem E1680CoreAt3489 : Lite.pack row 3489 8 = true := by decide +kernel
theorem E1680CoreAt3497 : Lite.pack row 3497 8 = true := by decide +kernel
theorem E1680CoreAt3505 : Lite.pack row 3505 8 = true := by decide +kernel
theorem E1680CoreAt3513 : Lite.pack row 3513 8 = true := by decide +kernel
theorem E1680CoreAt3521 : Lite.pack row 3521 8 = true := by decide +kernel
theorem E1680CoreAt3529 : Lite.pack row 3529 8 = true := by decide +kernel
theorem E1680CoreAt3537 : Lite.pack row 3537 8 = true := by decide +kernel
theorem E1680CoreAt3545 : Lite.pack row 3545 8 = true := by decide +kernel
theorem E1680CoreAt3553 : Lite.pack row 3553 8 = true := by decide +kernel
theorem E1680CoreAt3561 : Lite.pack row 3561 8 = true := by decide +kernel
theorem E1680CoreAt3569 : Lite.pack row 3569 8 = true := by decide +kernel
theorem E1680CoreAt3577 : Lite.pack row 3577 8 = true := by decide +kernel
theorem E1680CoreAt3585 : Lite.pack row 3585 8 = true := by decide +kernel
theorem E1680CoreAt3593 : Lite.pack row 3593 8 = true := by decide +kernel
theorem E1680CoreAt3601 : Lite.pack row 3601 8 = true := by decide +kernel
theorem E1680CoreAt3609 : Lite.pack row 3609 8 = true := by decide +kernel
theorem E1680CoreAt3617 : Lite.pack row 3617 8 = true := by decide +kernel
theorem E1680CoreAt3625 : Lite.pack row 3625 8 = true := by decide +kernel
theorem E1680CoreAt3633 : Lite.pack row 3633 8 = true := by decide +kernel
theorem E1680CoreAt3641 : Lite.pack row 3641 8 = true := by decide +kernel
theorem E1680CoreAt3649 : Lite.pack row 3649 8 = true := by decide +kernel
theorem E1680CoreAt3657 : Lite.pack row 3657 8 = true := by decide +kernel
theorem E1680CoreAt3665 : Lite.pack row 3665 8 = true := by decide +kernel
theorem E1680CoreAt3673 : Lite.pack row 3673 8 = true := by decide +kernel
theorem E1680CoreAt3681 : Lite.pack row 3681 8 = true := by decide +kernel
theorem E1680CoreAt3689 : Lite.pack row 3689 8 = true := by decide +kernel
theorem E1680CoreAt3697 : Lite.pack row 3697 4 = true := by decide +kernel

theorem E1680Core : Lite.pack row 3281 420 = true :=
  (Ladder.pair (f:=row) (a:=3281) (b:=3489) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=3281) (b:=3385) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=3281) (b:=3329) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3281) (b:=3305) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3281) (b:=3289) (n:=8) (m:=16) rfl E1680CoreAt3281 (Ladder.pair (f:=row) (a:=3289) (b:=3297) (n:=8) (m:=8) rfl E1680CoreAt3289 E1680CoreAt3297)) (Ladder.pair (f:=row) (a:=3305) (b:=3313) (n:=8) (m:=16) rfl E1680CoreAt3305 (Ladder.pair (f:=row) (a:=3313) (b:=3321) (n:=8) (m:=8) rfl E1680CoreAt3313 E1680CoreAt3321))) (Ladder.pair (f:=row) (a:=3329) (b:=3353) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3329) (b:=3337) (n:=8) (m:=16) rfl E1680CoreAt3329 (Ladder.pair (f:=row) (a:=3337) (b:=3345) (n:=8) (m:=8) rfl E1680CoreAt3337 E1680CoreAt3345)) (Ladder.pair (f:=row) (a:=3353) (b:=3369) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3353) (b:=3361) (n:=8) (m:=8) rfl E1680CoreAt3353 E1680CoreAt3361) (Ladder.pair (f:=row) (a:=3369) (b:=3377) (n:=8) (m:=8) rfl E1680CoreAt3369 E1680CoreAt3377)))) (Ladder.pair (f:=row) (a:=3385) (b:=3433) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3385) (b:=3409) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3385) (b:=3393) (n:=8) (m:=16) rfl E1680CoreAt3385 (Ladder.pair (f:=row) (a:=3393) (b:=3401) (n:=8) (m:=8) rfl E1680CoreAt3393 E1680CoreAt3401)) (Ladder.pair (f:=row) (a:=3409) (b:=3417) (n:=8) (m:=16) rfl E1680CoreAt3409 (Ladder.pair (f:=row) (a:=3417) (b:=3425) (n:=8) (m:=8) rfl E1680CoreAt3417 E1680CoreAt3425))) (Ladder.pair (f:=row) (a:=3433) (b:=3457) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3433) (b:=3441) (n:=8) (m:=16) rfl E1680CoreAt3433 (Ladder.pair (f:=row) (a:=3441) (b:=3449) (n:=8) (m:=8) rfl E1680CoreAt3441 E1680CoreAt3449)) (Ladder.pair (f:=row) (a:=3457) (b:=3473) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3457) (b:=3465) (n:=8) (m:=8) rfl E1680CoreAt3457 E1680CoreAt3465) (Ladder.pair (f:=row) (a:=3473) (b:=3481) (n:=8) (m:=8) rfl E1680CoreAt3473 E1680CoreAt3481))))) (Ladder.pair (f:=row) (a:=3489) (b:=3593) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=3489) (b:=3537) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=3489) (b:=3513) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=3489) (b:=3497) (n:=8) (m:=16) rfl E1680CoreAt3489 (Ladder.pair (f:=row) (a:=3497) (b:=3505) (n:=8) (m:=8) rfl E1680CoreAt3497 E1680CoreAt3505)) (Ladder.pair (f:=row) (a:=3513) (b:=3521) (n:=8) (m:=16) rfl E1680CoreAt3513 (Ladder.pair (f:=row) (a:=3521) (b:=3529) (n:=8) (m:=8) rfl E1680CoreAt3521 E1680CoreAt3529))) (Ladder.pair (f:=row) (a:=3537) (b:=3561) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3537) (b:=3545) (n:=8) (m:=16) rfl E1680CoreAt3537 (Ladder.pair (f:=row) (a:=3545) (b:=3553) (n:=8) (m:=8) rfl E1680CoreAt3545 E1680CoreAt3553)) (Ladder.pair (f:=row) (a:=3561) (b:=3577) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3561) (b:=3569) (n:=8) (m:=8) rfl E1680CoreAt3561 E1680CoreAt3569) (Ladder.pair (f:=row) (a:=3577) (b:=3585) (n:=8) (m:=8) rfl E1680CoreAt3577 E1680CoreAt3585)))) (Ladder.pair (f:=row) (a:=3593) (b:=3649) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=3593) (b:=3617) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=3593) (b:=3601) (n:=8) (m:=16) rfl E1680CoreAt3593 (Ladder.pair (f:=row) (a:=3601) (b:=3609) (n:=8) (m:=8) rfl E1680CoreAt3601 E1680CoreAt3609)) (Ladder.pair (f:=row) (a:=3617) (b:=3633) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=3617) (b:=3625) (n:=8) (m:=8) rfl E1680CoreAt3617 E1680CoreAt3625) (Ladder.pair (f:=row) (a:=3633) (b:=3641) (n:=8) (m:=8) rfl E1680CoreAt3633 E1680CoreAt3641))) (Ladder.pair (f:=row) (a:=3649) (b:=3673) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=3649) (b:=3657) (n:=8) (m:=16) rfl E1680CoreAt3649 (Ladder.pair (f:=row) (a:=3657) (b:=3665) (n:=8) (m:=8) rfl E1680CoreAt3657 E1680CoreAt3665)) (Ladder.pair (f:=row) (a:=3673) (b:=3689) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=3673) (b:=3681) (n:=8) (m:=8) rfl E1680CoreAt3673 E1680CoreAt3681) (Ladder.pair (f:=row) (a:=3689) (b:=3697) (n:=8) (m:=4) rfl E1680CoreAt3689 E1680CoreAt3697))))))

#print axioms E1680Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
