module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece271 : Region 92 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece272 : Region 93 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece274 : Region 94 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece275 : Region 95 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece293 : Region 96 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece294 : Region 97 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece296 : Region 98 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece297 : Region 99 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece300 : Region 100 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece301 : Region 101 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece303 : Region 102 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece304 : Region 103 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece308 : Region 104 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece309 : Region 105 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece311 : Region 106 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece312 : Region 107 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece315 : Region 108 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece316 : Region 109 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1c6bb7)])
  decide +kernel

theorem sweepPiece318 : Region 110 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece319 : Region 111 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece325 : Region 112 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece326 : Region 113 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece328 : Region 114 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece329 : Region 115 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece332 : Region 116 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece333 : Region 117 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece335 : Region 118 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece336 : Region 119 11 0x1000 := by
  apply accepted_sound (j := 4) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece373 : Region 142 11 0x1000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece374 : Region 143 11 0x1000 := by
  apply accepted_sound (j := 3) (xs := [
    (12, 0x1cbb7)])
  decide +kernel

theorem sweepPiece556 : Region 28 7 0x1000 := by
  apply accepted_sound (j := 2) (xs := [
    (12, 0xab)])
  decide +kernel

theorem sweepPiece557 : Region 29 7 0x1000 := by
  apply accepted_sound (j := 2) (xs := [
    (12, 0x1)])
  decide +kernel

theorem sweepPiece4 : Region 0 7 0x700 := by
  apply accepted_sound (j := 7) (xs := [
    (8, 0x1),
    (9, 0xab),
    (10, 0xf2bb7)])
  decide +kernel

theorem sweepPiece130 : Region 1 6 0xc1 := by
  apply accepted_sound (j := 5) (xs := [
    (0, 0x55d977),
    (6, 0x1),
    (7, 0x1)])
  decide +kernel

theorem sweepPiece345 : Region 2 5 0x30 := by
  apply accepted_sound (j := 3) (xs := [
    (4, 0x1),
    (5, 0xab)])
  decide +kernel

theorem sweepPiece2 : Region 0 5 0x30 := by
  apply accepted_sound (j := 5) (xs := [
    (4, 0x1),
    (5, 0x1)])
  decide +kernel

theorem sweepPiece202 : Region 1 5 0x30 := by
  apply accepted_sound (j := 4) (xs := [
    (4, 0x1),
    (5, 0x1)])
  decide +kernel

theorem sweepPiece1 : Region 0 4 0xc := by
  apply accepted_sound (j := 4) (xs := [
    (2, 0x1),
    (3, 0x1)])
  decide +kernel

theorem sweepPiece344 : Region 1 4 0xc := by
  apply accepted_sound (j := 3) (xs := [
    (2, 0x1),
    (3, 0x1)])
  decide +kernel

theorem sweepPiece482 : Region 2 4 0x4 := by
  apply accepted_sound (j := 2) (xs := [
    (2, 0x1)])
  decide +kernel

theorem sweepPiece481 : Region 1 3 0x2 := by
  apply accepted_sound (j := 2) (xs := [
    (1, 0x1)])
  decide +kernel

theorem sweepPiece454 : Region 58 9 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece455 : Region 59 9 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece458 : Region 120 10 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece459 : Region 121 10 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece460 : Region 122 10 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece461 : Region 246 11 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece462 : Region 247 11 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece464 : Region 248 11 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece465 : Region 498 12 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece466 : Region 499 12 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece467 : Region 500 12 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece468 : Region 1002 13 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x1557677)])
  decide +kernel

theorem sweepPiece590 : Region 28 6 0x1 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x973b)])
  decide +kernel

theorem sweepPiece591 : Region 29 6 0x1 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x973b)])
  decide +kernel

theorem sweepPiece593 : Region 30 6 0x1 := by
  apply accepted_sound (j := 1) (xs := [
    (0, 0x973b)])
  decide +kernel

theorem sweepPiece470 : Region 1004 13 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece471 : Region 1005 13 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece472 : Region 1006 13 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece473 : Region 1007 13 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece474 : Region 504 12 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece475 : Region 505 12 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece476 : Region 506 12 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece477 : Region 507 12 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece478 : Region 508 12 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece479 : Region 509 12 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece480 : Region 255 11 0x1 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece494 : Region 256 11 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece495 : Region 257 11 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece496 : Region 258 11 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece497 : Region 259 11 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece498 : Region 130 10 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece499 : Region 131 10 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece501 : Region 132 10 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece502 : Region 133 10 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece503 : Region 134 10 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece504 : Region 135 10 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece507 : Region 68 9 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece508 : Region 69 9 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece510 : Region 70 9 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece511 : Region 71 9 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece515 : Region 72 9 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece516 : Region 73 9 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece529 : Region 40 8 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

theorem sweepPiece530 : Region 41 8 0x1 := by
  apply accepted_sound (j := 2) (xs := [
    (0, 0xb3b)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
