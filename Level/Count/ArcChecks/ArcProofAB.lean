module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece266 : Region 45 10 0x2e000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0xbcae77),
    (14, 0x5bcbb7),
    (15, 0x4bc8decf),
    (17, 0x373b7)])
  decide +kernel

theorem sweepPiece463 : Region 31 8 0x3f000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x757),
    (13, 0x73b7),
    (14, 0x1c6bb7),
    (15, 0xf3b7),
    (16, 0x3c7b7),
    (17, 0x73b7)])
  decide +kernel

theorem sweepPiece263 : Region 44 10 0x2e000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0xbcae77),
    (14, 0x1bcbb7),
    (15, 0x4bc8decf),
    (17, 0x373b7)])
  decide +kernel

theorem sweepPiece450 : Region 28 8 0x3d000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x1db7),
    (14, 0x13c6bb7),
    (15, 0x2f3b7),
    (16, 0xbc7b7),
    (17, 0x1c7b7)])
  decide +kernel

theorem sweepPiece575 : Region 20 6 0x7f859 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x273b),
    (3, 0x1),
    (4, 0xab),
    (6, 0x1),
    (11, 0x1),
    (12, 0x1),
    (13, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0xab),
    (17, 0x1),
    (18, 0x1)])
  decide +kernel

theorem sweepPiece576 : Region 21 6 0x7f859 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x273b),
    (3, 0x1),
    (4, 0xab),
    (6, 0x1),
    (11, 0x1),
    (12, 0x1),
    (13, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0x1),
    (17, 0x1),
    (18, 0x1)])
  decide +kernel

theorem sweepPiece570 : Region 19 6 0x7f841 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x273b),
    (6, 0x1),
    (11, 0x1),
    (12, 0x1),
    (13, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0xab),
    (17, 0x1),
    (18, 0xab)])
  decide +kernel

theorem sweepPiece493 : Region 32 8 0x2f000 := by
  apply accepted_sound (j := 2) (xs := [
    (12, 0xab),
    (13, 0x73b7),
    (14, 0x72bb7),
    (15, 0xbcbb7),
    (17, 0xf17b7)])
  decide +kernel

theorem sweepPiece361 : Region 64 10 0x17800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x757),
    (12, 0x1cbb7),
    (13, 0x1c6bb7),
    (14, 0x11bcae77),
    (16, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece362 : Region 65 10 0x17800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x757),
    (12, 0x1cbb7),
    (13, 0x1c6bb7),
    (14, 0x11bcae77),
    (16, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece364 : Region 66 10 0x17800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x757),
    (12, 0x1cbb7),
    (13, 0x1c6bb7),
    (14, 0x11bcae77),
    (16, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece365 : Region 67 10 0x17800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x757),
    (12, 0x1cbb7),
    (13, 0x1c6bb7),
    (14, 0x11bcae77),
    (16, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece384 : Region 38 9 0x1d800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0xab),
    (12, 0x1cbb7),
    (14, 0x11bcae77),
    (15, 0x6f27b7),
    (16, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece387 : Region 39 9 0x1d800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0xab),
    (12, 0x1cbb7),
    (14, 0x11bcae77),
    (15, 0x6f27b7),
    (16, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece396 : Region 40 9 0x1d800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x2db),
    (12, 0x73b7),
    (14, 0x1bcae77),
    (15, 0x1bcbb7),
    (16, 0xbc8decf)])
  decide +kernel

theorem sweepPiece399 : Region 41 9 0x1d800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x2db),
    (12, 0x73b7),
    (14, 0xbcae77),
    (15, 0x1bcbb7),
    (16, 0xbc8decf)])
  decide +kernel

theorem sweepPiece403 : Region 42 9 0x1d800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0x2db),
    (12, 0x73b7),
    (14, 0xbcae77),
    (15, 0x1bcbb7),
    (16, 0x2f25ecf)])
  decide +kernel

theorem sweepPiece368 : Region 68 10 0x17000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x1cbb7),
    (13, 0x1c6bb7),
    (14, 0x11bcae77),
    (16, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece406 : Region 43 9 0x1d800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0xab),
    (12, 0x73b7),
    (14, 0xbcae77),
    (15, 0x1bcbb7),
    (16, 0x2f25ecf)])
  decide +kernel

theorem sweepPiece369 : Region 69 10 0x17000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x1cbb7),
    (13, 0x1c6bb7),
    (14, 0x1bcae77),
    (16, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece550 : Region 25 7 0x1f001 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b),
    (12, 0xab),
    (13, 0xab),
    (14, 0xab),
    (15, 0x757),
    (16, 0xab)])
  decide +kernel

theorem sweepPiece270 : Region 46 10 0xe000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0x1bcae77),
    (14, 0x5bcbb7),
    (15, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece273 : Region 47 10 0xe000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0x1bcae77),
    (14, 0x5bcbb7),
    (15, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece292 : Region 48 10 0xe000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0xbcae77),
    (14, 0x15bcbb7),
    (15, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece418 : Region 46 9 0xf000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x73b7),
    (13, 0x1c6bb7),
    (14, 0xbcae77),
    (15, 0x2f3b7)])
  decide +kernel

theorem sweepPiece295 : Region 49 10 0xe000 := by
  apply accepted_sound (j := 4) (xs := [
    (13, 0xbcae77),
    (14, 0x1bcbb7),
    (15, 0x4bc8decf)])
  decide +kernel

theorem sweepPiece419 : Region 47 9 0xf000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x73b7),
    (13, 0x1c6bb7),
    (14, 0x2f2bb7),
    (15, 0x2f3b7)])
  decide +kernel

theorem sweepPiece436 : Region 48 9 0xf000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x73b7),
    (13, 0x1c6bb7),
    (14, 0x2f2bb7),
    (15, 0x2f3b7)])
  decide +kernel

theorem sweepPiece437 : Region 49 9 0xf000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x73b7),
    (13, 0x1c6bb7),
    (14, 0x3cbb7),
    (15, 0x2f3b7)])
  decide +kernel

theorem sweepPiece583 : Region 24 6 0x1e009 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x973b),
    (3, 0xab),
    (13, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0x1)])
  decide +kernel

theorem sweepPiece584 : Region 25 6 0x1e009 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x973b),
    (3, 0xab),
    (13, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0x1)])
  decide +kernel

theorem sweepPiece586 : Region 26 6 0x1e009 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x973b),
    (3, 0xab),
    (13, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0x1)])
  decide +kernel

theorem sweepPiece587 : Region 27 6 0x1e009 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x973b),
    (3, 0xab),
    (13, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0x1)])
  decide +kernel

theorem sweepPiece578 : Region 22 6 0x1d009 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x273b),
    (3, 0xab),
    (12, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0x1)])
  decide +kernel

theorem sweepPiece579 : Region 23 6 0x1d009 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x273b),
    (3, 0xab),
    (12, 0x1),
    (14, 0x1),
    (15, 0x1),
    (16, 0x1)])
  decide +kernel

theorem sweepPiece414 : Region 45 9 0xd800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0xab),
    (12, 0x73b7),
    (14, 0xbcae77),
    (15, 0x2f3b7)])
  decide +kernel

theorem sweepPiece517 : Region 37 8 0xf001 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b),
    (12, 0xab),
    (13, 0x9db),
    (14, 0x33b7),
    (15, 0x73b7)])
  decide +kernel

theorem sweepPiece506 : Region 34 8 0xf000 := by
  apply accepted_sound (j := 2) (xs := [
    (12, 0xab),
    (13, 0x33b7),
    (14, 0x1cbb7),
    (15, 0x3cbb7)])
  decide +kernel

theorem sweepPiece509 : Region 35 8 0xf000 := by
  apply accepted_sound (j := 2) (xs := [
    (12, 0xab),
    (13, 0x33b7),
    (14, 0x73b7),
    (15, 0xf3b7)])
  decide +kernel

theorem sweepPiece514 : Region 36 8 0xf000 := by
  apply accepted_sound (j := 2) (xs := [
    (12, 0xab),
    (13, 0x25db),
    (14, 0x73b7),
    (15, 0xf3b7)])
  decide +kernel

theorem sweepPiece299 : Region 50 10 0xc000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x1bcbb7),
    (15, 0x12f25ecf)])
  decide +kernel

theorem sweepPiece302 : Region 51 10 0xc000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x6f3b7),
    (15, 0x2f25ecf)])
  decide +kernel

theorem sweepPiece439 : Region 50 9 0xb000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x1db7),
    (13, 0x1cbb7),
    (15, 0xf3b7)])
  decide +kernel

theorem sweepPiece440 : Region 51 9 0xb000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x757),
    (13, 0x1cbb7),
    (15, 0xf3b7)])
  decide +kernel

theorem sweepPiece371 : Region 70 10 0x7000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x1c6bb7),
    (13, 0x1c6bb7),
    (14, 0x1bcae77)])
  decide +kernel

theorem sweepPiece378 : Region 72 10 0x7000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x1c6bb7),
    (13, 0x1c6bb7),
    (14, 0x1bcae77)])
  decide +kernel

theorem sweepPiece379 : Region 73 10 0x7000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x72bb7),
    (13, 0x1c6bb7),
    (14, 0xbcae77)])
  decide +kernel

theorem sweepPiece342 : Region 62 10 0x7000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7),
    (13, 0x5c6bb7),
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece343 : Region 63 10 0x7000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7),
    (13, 0x5c6bb7),
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece226 : Region 68 11 0x8000 := by
  apply accepted_sound (j := 4) (xs := [
    (15, 0x13c8decf)])
  decide +kernel

theorem sweepPiece227 : Region 69 11 0x8000 := by
  apply accepted_sound (j := 4) (xs := [
    (15, 0x13c8decf)])
  decide +kernel

theorem sweepPiece372 : Region 71 10 0x6000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7),
    (14, 0x1bcae77)])
  decide +kernel

theorem sweepPiece339 : Region 60 10 0x5000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7),
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece340 : Region 61 10 0x5000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7),
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece446 : Region 54 9 0x3801 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x557677),
    (11, 0xab),
    (12, 0x757),
    (13, 0x73b7)])
  decide +kernel

theorem sweepPiece447 : Region 55 9 0x3801 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x557677),
    (11, 0xab),
    (12, 0x757),
    (13, 0x73b7)])
  decide +kernel

theorem sweepPiece519 : Region 38 8 0x4001 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b),
    (14, 0x9db)])
  decide +kernel

theorem sweepPiece520 : Region 39 8 0x4001 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b),
    (14, 0x9db)])
  decide +kernel

theorem sweepPiece552 : Region 26 7 0x7000 := by
  apply accepted_sound (j := 2) (xs := [
    (12, 0xab),
    (13, 0xab),
    (14, 0xab)])
  decide +kernel

theorem sweepPiece553 : Region 27 7 0x7000 := by
  apply accepted_sound (j := 2) (xs := [
    (12, 0xab),
    (13, 0xab),
    (14, 0xab)])
  decide +kernel

theorem sweepPiece307 : Region 52 10 0x4000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece310 : Region 53 10 0x4000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece314 : Region 54 10 0x4000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece317 : Region 55 10 0x4000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece324 : Region 56 10 0x4000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece327 : Region 57 10 0x4000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece331 : Region 58 10 0x4000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece334 : Region 59 10 0x4000 := by
  apply accepted_sound (j := 4) (xs := [
    (14, 0x6f3b7)])
  decide +kernel

theorem sweepPiece452 : Region 57 9 0x2801 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x557677),
    (11, 0xab),
    (13, 0x33b7)])
  decide +kernel

theorem sweepPiece443 : Region 52 9 0x3800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0xab),
    (12, 0x757),
    (13, 0x1cbb7)])
  decide +kernel

theorem sweepPiece444 : Region 53 9 0x3800 := by
  apply accepted_sound (j := 3) (xs := [
    (11, 0xab),
    (12, 0x757),
    (13, 0x1cbb7)])
  decide +kernel

theorem sweepPiece381 : Region 74 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece382 : Region 75 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece385 : Region 76 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece386 : Region 77 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece388 : Region 78 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece389 : Region 79 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece397 : Region 80 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece398 : Region 81 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece400 : Region 82 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece401 : Region 83 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece404 : Region 84 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece405 : Region 85 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece407 : Region 86 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece408 : Region 87 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece412 : Region 88 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece413 : Region 89 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x72bb7)])
  decide +kernel

theorem sweepPiece415 : Region 90 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1cbb7)])
  decide +kernel

theorem sweepPiece416 : Region 91 10 0x2000 := by
  apply accepted_sound (j := 3) (xs := [
    (13, 0x1cbb7)])
  decide +kernel

theorem sweepPiece238 : Region 78 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece239 : Region 79 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece249 : Region 80 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece250 : Region 81 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece252 : Region 82 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece253 : Region 83 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece256 : Region 84 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece257 : Region 85 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece259 : Region 86 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece260 : Region 87 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece264 : Region 88 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece265 : Region 89 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece267 : Region 90 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece268 : Region 91 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece3 : Region 0 6 0xc1 := by
  apply accepted_sound (j := 6) (xs := [
    (0, 0x1576577),
    (6, 0x1),
    (7, 0x1)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
