module

public import Level.Count.Power.PowerLocalCover

/-! # Local packets for skips 3 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerLocal

set_option maxRecDepth 5000

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d32at1 : Covered 3 5 1 1 32 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d64at5 : Covered 3 5 1 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d64at7 : Covered 3 5 1 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d64at9 : Covered 3 5 1 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d64at11 : Covered 3 5 1 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d64at13 : Covered 3 5 1 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d64at15 : Covered 3 5 1 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d64at17 : Covered 3 5 1 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at37 : Covered 3 5 1 37 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at39 : Covered 3 5 1 39 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at41 : Covered 3 5 1 41 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at43 : Covered 3 5 1 43 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at45 : Covered 3 5 1 45 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at47 : Covered 3 5 1 47 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d64at25 : Covered 3 5 1 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at53 : Covered 3 5 1 53 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at55 : Covered 3 5 1 55 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at57 : Covered 3 5 1 57 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at59 : Covered 3 5 1 59 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at61 : Covered 3 5 1 61 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b1d128at63 : Covered 3 5 1 63 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b1 : Covered 3 5 1 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b1d32at1
    (halves (by decide)
    packet3b1d64at5
    packet3b1d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b1d64at9
    packet3b1d64at11)
    (halves (by decide)
    packet3b1d64at13
    packet3b1d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b1d64at17
    (halves (by decide)
    packet3b1d128at37
    packet3b1d128at39))
    (halves (by decide)
    (halves (by decide)
    packet3b1d128at41
    packet3b1d128at43)
    (halves (by decide)
    packet3b1d128at45
    packet3b1d128at47)))
    (halves (by decide)
    (halves (by decide)
    packet3b1d64at25
    (halves (by decide)
    packet3b1d128at53
    packet3b1d128at55))
    (halves (by decide)
    (halves (by decide)
    packet3b1d128at57
    packet3b1d128at59)
    (halves (by decide)
    packet3b1d128at61
    packet3b1d128at63)))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at1 : Covered 3 5 3 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at3 : Covered 3 5 3 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at5 : Covered 3 5 3 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at7 : Covered 3 5 3 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at9 : Covered 3 5 3 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at11 : Covered 3 5 3 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at13 : Covered 3 5 3 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at15 : Covered 3 5 3 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at17 : Covered 3 5 3 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at19 : Covered 3 5 3 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at21 : Covered 3 5 3 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at23 : Covered 3 5 3 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at25 : Covered 3 5 3 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at27 : Covered 3 5 3 27 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at29 : Covered 3 5 3 29 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b3d64at31 : Covered 3 5 3 31 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b3 : Covered 3 5 3 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b3d64at1
    packet3b3d64at3)
    (halves (by decide)
    packet3b3d64at5
    packet3b3d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b3d64at9
    packet3b3d64at11)
    (halves (by decide)
    packet3b3d64at13
    packet3b3d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b3d64at17
    packet3b3d64at19)
    (halves (by decide)
    packet3b3d64at21
    packet3b3d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b3d64at25
    packet3b3d64at27)
    (halves (by decide)
    packet3b3d64at29
    packet3b3d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at1 : Covered 3 5 5 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at3 : Covered 3 5 5 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at5 : Covered 3 5 5 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at7 : Covered 3 5 5 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at9 : Covered 3 5 5 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at11 : Covered 3 5 5 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at13 : Covered 3 5 5 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at15 : Covered 3 5 5 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at17 : Covered 3 5 5 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at19 : Covered 3 5 5 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at21 : Covered 3 5 5 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at23 : Covered 3 5 5 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d128at49 : Covered 3 5 5 49 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d128at51 : Covered 3 5 5 51 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d128at53 : Covered 3 5 5 53 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d128at55 : Covered 3 5 5 55 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at29 : Covered 3 5 5 29 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b5d64at31 : Covered 3 5 5 31 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b5 : Covered 3 5 5 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b5d64at1
    packet3b5d64at3)
    (halves (by decide)
    packet3b5d64at5
    packet3b5d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b5d64at9
    packet3b5d64at11)
    (halves (by decide)
    packet3b5d64at13
    packet3b5d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b5d64at17
    packet3b5d64at19)
    (halves (by decide)
    packet3b5d64at21
    packet3b5d64at23))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b5d128at49
    packet3b5d128at51)
    (halves (by decide)
    packet3b5d128at53
    packet3b5d128at55))
    (halves (by decide)
    packet3b5d64at29
    packet3b5d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at1 : Covered 3 5 7 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at3 : Covered 3 5 7 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at5 : Covered 3 5 7 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at7 : Covered 3 5 7 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at9 : Covered 3 5 7 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at11 : Covered 3 5 7 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at13 : Covered 3 5 7 13 64 :=
  leaf 7 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at15 : Covered 3 5 7 15 64 :=
  leaf 7 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at17 : Covered 3 5 7 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at19 : Covered 3 5 7 19 64 :=
  leaf 7 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at21 : Covered 3 5 7 21 64 :=
  leaf 7 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at23 : Covered 3 5 7 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d64at25 : Covered 3 5 7 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d128at53 : Covered 3 5 7 53 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d128at55 : Covered 3 5 7 55 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d128at57 : Covered 3 5 7 57 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d128at59 : Covered 3 5 7 59 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d128at61 : Covered 3 5 7 61 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b7d128at63 : Covered 3 5 7 63 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b7 : Covered 3 5 7 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b7d64at1
    packet3b7d64at3)
    (halves (by decide)
    packet3b7d64at5
    packet3b7d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b7d64at9
    packet3b7d64at11)
    (halves (by decide)
    packet3b7d64at13
    packet3b7d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b7d64at17
    packet3b7d64at19)
    (halves (by decide)
    packet3b7d64at21
    packet3b7d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b7d64at25
    (halves (by decide)
    packet3b7d128at53
    packet3b7d128at55))
    (halves (by decide)
    (halves (by decide)
    packet3b7d128at57
    packet3b7d128at59)
    (halves (by decide)
    packet3b7d128at61
    packet3b7d128at63)))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at1 : Covered 3 5 9 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at3 : Covered 3 5 9 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at5 : Covered 3 5 9 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at7 : Covered 3 5 9 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at9 : Covered 3 5 9 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at11 : Covered 3 5 9 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at13 : Covered 3 5 9 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at15 : Covered 3 5 9 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at17 : Covered 3 5 9 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at19 : Covered 3 5 9 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at21 : Covered 3 5 9 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at23 : Covered 3 5 9 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at25 : Covered 3 5 9 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d64at27 : Covered 3 5 9 27 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d128at57 : Covered 3 5 9 57 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d128at59 : Covered 3 5 9 59 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d128at61 : Covered 3 5 9 61 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b9d128at63 : Covered 3 5 9 63 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b9 : Covered 3 5 9 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b9d64at1
    packet3b9d64at3)
    (halves (by decide)
    packet3b9d64at5
    packet3b9d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b9d64at9
    packet3b9d64at11)
    (halves (by decide)
    packet3b9d64at13
    packet3b9d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b9d64at17
    packet3b9d64at19)
    (halves (by decide)
    packet3b9d64at21
    packet3b9d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b9d64at25
    packet3b9d64at27)
    (halves (by decide)
    (halves (by decide)
    packet3b9d128at57
    packet3b9d128at59)
    (halves (by decide)
    packet3b9d128at61
    packet3b9d128at63)))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at1 : Covered 3 5 11 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at3 : Covered 3 5 11 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at5 : Covered 3 5 11 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at7 : Covered 3 5 11 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at9 : Covered 3 5 11 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at11 : Covered 3 5 11 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at13 : Covered 3 5 11 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at15 : Covered 3 5 11 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at17 : Covered 3 5 11 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at19 : Covered 3 5 11 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at21 : Covered 3 5 11 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at23 : Covered 3 5 11 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at25 : Covered 3 5 11 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at27 : Covered 3 5 11 27 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d64at29 : Covered 3 5 11 29 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d128at61 : Covered 3 5 11 61 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b11d128at63 : Covered 3 5 11 63 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b11 : Covered 3 5 11 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b11d64at1
    packet3b11d64at3)
    (halves (by decide)
    packet3b11d64at5
    packet3b11d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b11d64at9
    packet3b11d64at11)
    (halves (by decide)
    packet3b11d64at13
    packet3b11d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b11d64at17
    packet3b11d64at19)
    (halves (by decide)
    packet3b11d64at21
    packet3b11d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b11d64at25
    packet3b11d64at27)
    (halves (by decide)
    packet3b11d64at29
    (halves (by decide)
    packet3b11d128at61
    packet3b11d128at63)))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d64at1 : Covered 3 5 13 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d64at3 : Covered 3 5 13 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d64at5 : Covered 3 5 13 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d64at7 : Covered 3 5 13 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d64at9 : Covered 3 5 13 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d64at11 : Covered 3 5 13 11 64 :=
  leaf 7 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d64at13 : Covered 3 5 13 13 64 :=
  leaf 7 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d128at29 : Covered 3 5 13 29 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d128at31 : Covered 3 5 13 31 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d128at33 : Covered 3 5 13 33 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at69 : Covered 3 5 13 69 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at71 : Covered 3 5 13 71 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at73 : Covered 3 5 13 73 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at75 : Covered 3 5 13 75 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at153 : Covered 3 5 13 153 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at155 : Covered 3 5 13 155 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at157 : Covered 3 5 13 157 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at159 : Covered 3 5 13 159 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at161 : Covered 3 5 13 161 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at163 : Covered 3 5 13 163 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at165 : Covered 3 5 13 165 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at167 : Covered 3 5 13 167 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at169 : Covered 3 5 13 169 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at171 : Covered 3 5 13 171 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at173 : Covered 3 5 13 173 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at175 : Covered 3 5 13 175 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at177 : Covered 3 5 13 177 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at179 : Covered 3 5 13 179 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at181 : Covered 3 5 13 181 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at183 : Covered 3 5 13 183 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at185 : Covered 3 5 13 185 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at187 : Covered 3 5 13 187 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at189 : Covered 3 5 13 189 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at191 : Covered 3 5 13 191 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at193 : Covered 3 5 13 193 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d512at195 : Covered 3 5 13 195 512 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at99 : Covered 3 5 13 99 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at101 : Covered 3 5 13 101 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at103 : Covered 3 5 13 103 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at105 : Covered 3 5 13 105 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at107 : Covered 3 5 13 107 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at109 : Covered 3 5 13 109 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d256at111 : Covered 3 5 13 111 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d128at57 : Covered 3 5 13 57 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d128at59 : Covered 3 5 13 59 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d128at61 : Covered 3 5 13 61 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b13d128at63 : Covered 3 5 13 63 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b13 : Covered 3 5 13 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b13d64at1
    packet3b13d64at3)
    (halves (by decide)
    packet3b13d64at5
    packet3b13d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b13d64at9
    packet3b13d64at11)
    (halves (by decide)
    packet3b13d64at13
    (halves (by decide)
    packet3b13d128at29
    packet3b13d128at31))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b13d128at33
    (halves (by decide)
    packet3b13d256at69
    packet3b13d256at71))
    (halves (by decide)
    (halves (by decide)
    packet3b13d256at73
    packet3b13d256at75)
    (halves (by decide)
    (halves (by decide)
    packet3b13d512at153
    packet3b13d512at155)
    (halves (by decide)
    packet3b13d512at157
    packet3b13d512at159))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b13d512at161
    packet3b13d512at163)
    (halves (by decide)
    packet3b13d512at165
    packet3b13d512at167))
    (halves (by decide)
    (halves (by decide)
    packet3b13d512at169
    packet3b13d512at171)
    (halves (by decide)
    packet3b13d512at173
    packet3b13d512at175)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b13d512at177
    packet3b13d512at179)
    (halves (by decide)
    packet3b13d512at181
    packet3b13d512at183))
    (halves (by decide)
    (halves (by decide)
    packet3b13d512at185
    packet3b13d512at187)
    (halves (by decide)
    packet3b13d512at189
    packet3b13d512at191)))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b13d512at193
    packet3b13d512at195)
    packet3b13d256at99)
    (halves (by decide)
    packet3b13d256at101
    packet3b13d256at103))
    (halves (by decide)
    (halves (by decide)
    packet3b13d256at105
    packet3b13d256at107)
    (halves (by decide)
    packet3b13d256at109
    packet3b13d256at111)))
    (halves (by decide)
    (halves (by decide)
    packet3b13d128at57
    packet3b13d128at59)
    (halves (by decide)
    packet3b13d128at61
    packet3b13d128at63)))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at1 : Covered 3 5 15 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at3 : Covered 3 5 15 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at5 : Covered 3 5 15 5 64 :=
  leaf 7 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at7 : Covered 3 5 15 7 64 :=
  leaf 7 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at9 : Covered 3 5 15 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at11 : Covered 3 5 15 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at13 : Covered 3 5 15 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at15 : Covered 3 5 15 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at17 : Covered 3 5 15 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at19 : Covered 3 5 15 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at21 : Covered 3 5 15 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at23 : Covered 3 5 15 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at25 : Covered 3 5 15 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at27 : Covered 3 5 15 27 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at29 : Covered 3 5 15 29 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b15d64at31 : Covered 3 5 15 31 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b15 : Covered 3 5 15 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b15d64at1
    packet3b15d64at3)
    (halves (by decide)
    packet3b15d64at5
    packet3b15d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b15d64at9
    packet3b15d64at11)
    (halves (by decide)
    packet3b15d64at13
    packet3b15d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b15d64at17
    packet3b15d64at19)
    (halves (by decide)
    packet3b15d64at21
    packet3b15d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b15d64at25
    packet3b15d64at27)
    (halves (by decide)
    packet3b15d64at29
    packet3b15d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d32at1 : Covered 3 5 17 1 32 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at5 : Covered 3 5 17 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at7 : Covered 3 5 17 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at9 : Covered 3 5 17 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at11 : Covered 3 5 17 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at13 : Covered 3 5 17 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at15 : Covered 3 5 17 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at17 : Covered 3 5 17 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at19 : Covered 3 5 17 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at21 : Covered 3 5 17 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d64at23 : Covered 3 5 17 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d128at49 : Covered 3 5 17 49 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d128at51 : Covered 3 5 17 51 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d128at53 : Covered 3 5 17 53 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d128at55 : Covered 3 5 17 55 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d128at57 : Covered 3 5 17 57 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d128at59 : Covered 3 5 17 59 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d128at61 : Covered 3 5 17 61 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d256at125 : Covered 3 5 17 125 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b17d256at127 : Covered 3 5 17 127 256 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b17 : Covered 3 5 17 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b17d32at1
    (halves (by decide)
    packet3b17d64at5
    packet3b17d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b17d64at9
    packet3b17d64at11)
    (halves (by decide)
    packet3b17d64at13
    packet3b17d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b17d64at17
    packet3b17d64at19)
    (halves (by decide)
    packet3b17d64at21
    packet3b17d64at23))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b17d128at49
    packet3b17d128at51)
    (halves (by decide)
    packet3b17d128at53
    packet3b17d128at55))
    (halves (by decide)
    (halves (by decide)
    packet3b17d128at57
    packet3b17d128at59)
    (halves (by decide)
    packet3b17d128at61
    (halves (by decide)
    packet3b17d256at125
    packet3b17d256at127))))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at1 : Covered 3 5 19 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at3 : Covered 3 5 19 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at5 : Covered 3 5 19 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at7 : Covered 3 5 19 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at9 : Covered 3 5 19 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at11 : Covered 3 5 19 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at13 : Covered 3 5 19 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at15 : Covered 3 5 19 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at17 : Covered 3 5 19 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at19 : Covered 3 5 19 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at21 : Covered 3 5 19 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at23 : Covered 3 5 19 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at25 : Covered 3 5 19 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at27 : Covered 3 5 19 27 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at29 : Covered 3 5 19 29 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b19d64at31 : Covered 3 5 19 31 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b19 : Covered 3 5 19 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b19d64at1
    packet3b19d64at3)
    (halves (by decide)
    packet3b19d64at5
    packet3b19d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b19d64at9
    packet3b19d64at11)
    (halves (by decide)
    packet3b19d64at13
    packet3b19d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b19d64at17
    packet3b19d64at19)
    (halves (by decide)
    packet3b19d64at21
    packet3b19d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b19d64at25
    packet3b19d64at27)
    (halves (by decide)
    packet3b19d64at29
    packet3b19d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at1 : Covered 3 5 21 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at3 : Covered 3 5 21 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at5 : Covered 3 5 21 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at7 : Covered 3 5 21 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at9 : Covered 3 5 21 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at11 : Covered 3 5 21 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at13 : Covered 3 5 21 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at15 : Covered 3 5 21 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at17 : Covered 3 5 21 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at19 : Covered 3 5 21 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at21 : Covered 3 5 21 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at23 : Covered 3 5 21 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at25 : Covered 3 5 21 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at27 : Covered 3 5 21 27 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d128at57 : Covered 3 5 21 57 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d128at59 : Covered 3 5 21 59 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b21d64at31 : Covered 3 5 21 31 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b21 : Covered 3 5 21 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b21d64at1
    packet3b21d64at3)
    (halves (by decide)
    packet3b21d64at5
    packet3b21d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b21d64at9
    packet3b21d64at11)
    (halves (by decide)
    packet3b21d64at13
    packet3b21d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b21d64at17
    packet3b21d64at19)
    (halves (by decide)
    packet3b21d64at21
    packet3b21d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b21d64at25
    packet3b21d64at27)
    (halves (by decide)
    (halves (by decide)
    packet3b21d128at57
    packet3b21d128at59)
    packet3b21d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at1 : Covered 3 5 23 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at3 : Covered 3 5 23 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at5 : Covered 3 5 23 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at7 : Covered 3 5 23 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at9 : Covered 3 5 23 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at11 : Covered 3 5 23 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at13 : Covered 3 5 23 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at15 : Covered 3 5 23 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at17 : Covered 3 5 23 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at19 : Covered 3 5 23 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at21 : Covered 3 5 23 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at23 : Covered 3 5 23 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at25 : Covered 3 5 23 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at27 : Covered 3 5 23 27 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at29 : Covered 3 5 23 29 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b23d64at31 : Covered 3 5 23 31 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b23 : Covered 3 5 23 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b23d64at1
    packet3b23d64at3)
    (halves (by decide)
    packet3b23d64at5
    packet3b23d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b23d64at9
    packet3b23d64at11)
    (halves (by decide)
    packet3b23d64at13
    packet3b23d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b23d64at17
    packet3b23d64at19)
    (halves (by decide)
    packet3b23d64at21
    packet3b23d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b23d64at25
    packet3b23d64at27)
    (halves (by decide)
    packet3b23d64at29
    packet3b23d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d64at1 : Covered 3 5 25 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d64at3 : Covered 3 5 25 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d64at5 : Covered 3 5 25 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d64at7 : Covered 3 5 25 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d64at9 : Covered 3 5 25 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d64at11 : Covered 3 5 25 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d64at13 : Covered 3 5 25 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d64at15 : Covered 3 5 25 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d64at17 : Covered 3 5 25 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at37 : Covered 3 5 25 37 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at39 : Covered 3 5 25 39 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at41 : Covered 3 5 25 41 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at43 : Covered 3 5 25 43 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at45 : Covered 3 5 25 45 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at47 : Covered 3 5 25 47 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at49 : Covered 3 5 25 49 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at51 : Covered 3 5 25 51 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at53 : Covered 3 5 25 53 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at55 : Covered 3 5 25 55 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at57 : Covered 3 5 25 57 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at59 : Covered 3 5 25 59 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at61 : Covered 3 5 25 61 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b25d128at63 : Covered 3 5 25 63 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b25 : Covered 3 5 25 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b25d64at1
    packet3b25d64at3)
    (halves (by decide)
    packet3b25d64at5
    packet3b25d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b25d64at9
    packet3b25d64at11)
    (halves (by decide)
    packet3b25d64at13
    packet3b25d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b25d64at17
    (halves (by decide)
    packet3b25d128at37
    packet3b25d128at39))
    (halves (by decide)
    (halves (by decide)
    packet3b25d128at41
    packet3b25d128at43)
    (halves (by decide)
    packet3b25d128at45
    packet3b25d128at47)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b25d128at49
    packet3b25d128at51)
    (halves (by decide)
    packet3b25d128at53
    packet3b25d128at55))
    (halves (by decide)
    (halves (by decide)
    packet3b25d128at57
    packet3b25d128at59)
    (halves (by decide)
    packet3b25d128at61
    packet3b25d128at63)))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at1 : Covered 3 5 27 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at3 : Covered 3 5 27 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at5 : Covered 3 5 27 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at7 : Covered 3 5 27 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at9 : Covered 3 5 27 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at21 : Covered 3 5 27 21 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at23 : Covered 3 5 27 23 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at25 : Covered 3 5 27 25 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at27 : Covered 3 5 27 27 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at29 : Covered 3 5 27 29 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at31 : Covered 3 5 27 31 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at33 : Covered 3 5 27 33 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at35 : Covered 3 5 27 35 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at37 : Covered 3 5 27 37 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d128at39 : Covered 3 5 27 39 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at21 : Covered 3 5 27 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at23 : Covered 3 5 27 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at25 : Covered 3 5 27 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at27 : Covered 3 5 27 27 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at29 : Covered 3 5 27 29 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b27d64at31 : Covered 3 5 27 31 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b27 : Covered 3 5 27 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b27d64at1
    packet3b27d64at3)
    (halves (by decide)
    packet3b27d64at5
    packet3b27d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b27d64at9
    (halves (by decide)
    packet3b27d128at21
    packet3b27d128at23))
    (halves (by decide)
    (halves (by decide)
    packet3b27d128at25
    packet3b27d128at27)
    (halves (by decide)
    packet3b27d128at29
    packet3b27d128at31))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b27d128at33
    packet3b27d128at35)
    (halves (by decide)
    packet3b27d128at37
    packet3b27d128at39))
    (halves (by decide)
    packet3b27d64at21
    packet3b27d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b27d64at25
    packet3b27d64at27)
    (halves (by decide)
    packet3b27d64at29
    packet3b27d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at1 : Covered 3 5 29 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at3 : Covered 3 5 29 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at5 : Covered 3 5 29 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at7 : Covered 3 5 29 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at9 : Covered 3 5 29 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at11 : Covered 3 5 29 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at13 : Covered 3 5 29 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at15 : Covered 3 5 29 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at17 : Covered 3 5 29 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at19 : Covered 3 5 29 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at21 : Covered 3 5 29 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d128at45 : Covered 3 5 29 45 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d128at47 : Covered 3 5 29 47 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d128at49 : Covered 3 5 29 49 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d128at51 : Covered 3 5 29 51 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d128at53 : Covered 3 5 29 53 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d128at55 : Covered 3 5 29 55 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at29 : Covered 3 5 29 29 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b29d64at31 : Covered 3 5 29 31 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b29 : Covered 3 5 29 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b29d64at1
    packet3b29d64at3)
    (halves (by decide)
    packet3b29d64at5
    packet3b29d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b29d64at9
    packet3b29d64at11)
    (halves (by decide)
    packet3b29d64at13
    packet3b29d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b29d64at17
    packet3b29d64at19)
    (halves (by decide)
    packet3b29d64at21
    (halves (by decide)
    packet3b29d128at45
    packet3b29d128at47)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b29d128at49
    packet3b29d128at51)
    (halves (by decide)
    packet3b29d128at53
    packet3b29d128at55))
    (halves (by decide)
    packet3b29d64at29
    packet3b29d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at1 : Covered 3 5 31 1 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at3 : Covered 3 5 31 3 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at5 : Covered 3 5 31 5 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at7 : Covered 3 5 31 7 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at9 : Covered 3 5 31 9 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at11 : Covered 3 5 31 11 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at13 : Covered 3 5 31 13 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at15 : Covered 3 5 31 15 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at17 : Covered 3 5 31 17 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at19 : Covered 3 5 31 19 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at21 : Covered 3 5 31 21 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at23 : Covered 3 5 31 23 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at25 : Covered 3 5 31 25 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at27 : Covered 3 5 31 27 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d64at29 : Covered 3 5 31 29 64 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d128at61 : Covered 3 5 31 61 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet3b31d128at63 : Covered 3 5 31 63 128 :=
  leaf 8 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone3b31 : Covered 3 5 31 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b31d64at1
    packet3b31d64at3)
    (halves (by decide)
    packet3b31d64at5
    packet3b31d64at7))
    (halves (by decide)
    (halves (by decide)
    packet3b31d64at9
    packet3b31d64at11)
    (halves (by decide)
    packet3b31d64at13
    packet3b31d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet3b31d64at17
    packet3b31d64at19)
    (halves (by decide)
    packet3b31d64at21
    packet3b31d64at23))
    (halves (by decide)
    (halves (by decide)
    packet3b31d64at25
    packet3b31d64at27)
    (halves (by decide)
    packet3b31d64at29
    (halves (by decide)
    packet3b31d128at61
    packet3b31d128at63)))))

theorem lift3 : Lifts 3 5 := by
  refine ⟨by decide,by decide,?_⟩
  intro i hi
  change i < 16 at hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
      i = 14 ∨ i = 15 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cone3b1
  · exact cone3b3
  · exact cone3b5
  · exact cone3b7
  · exact cone3b9
  · exact cone3b11
  · exact cone3b13
  · exact cone3b15
  · exact cone3b17
  · exact cone3b19
  · exact cone3b21
  · exact cone3b23
  · exact cone3b25
  · exact cone3b27
  · exact cone3b29
  · exact cone3b31

end CollatzLocal.Narrow.PowerLocal
end
