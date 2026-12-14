module

public import Level.Count.Power.PowerLocalCover

/-! # Local packets for skips 0 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerLocal

set_option maxRecDepth 5000

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b1d32at1 : Covered 0 6 1 1 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b1d32at3 : Covered 0 6 1 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b1d16at3 : Covered 0 6 1 3 16 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b1d16at5 : Covered 0 6 1 5 16 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b1d16at7 : Covered 0 6 1 7 16 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b1 : Covered 0 6 1 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b1d32at1
    packet0b1d32at3)
    packet0b1d16at3)
    (halves (by decide)
    packet0b1d16at5
    packet0b1d16at7))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b3d32at1 : Covered 0 6 3 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b3d32at3 : Covered 0 6 3 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b3d32at5 : Covered 0 6 3 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b3d32at7 : Covered 0 6 3 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b3d32at9 : Covered 0 6 3 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b3d64at21 : Covered 0 6 3 21 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b3d64at23 : Covered 0 6 3 23 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b3d32at13 : Covered 0 6 3 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b3d32at15 : Covered 0 6 3 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b3 : Covered 0 6 3 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b3d32at1
    packet0b3d32at3)
    (halves (by decide)
    packet0b3d32at5
    packet0b3d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b3d32at9
    (halves (by decide)
    packet0b3d64at21
    packet0b3d64at23))
    (halves (by decide)
    packet0b3d32at13
    packet0b3d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b5d32at1 : Covered 0 6 5 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b5d32at3 : Covered 0 6 5 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b5d32at5 : Covered 0 6 5 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b5d32at7 : Covered 0 6 5 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b5d32at9 : Covered 0 6 5 9 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b5d32at11 : Covered 0 6 5 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b5d32at13 : Covered 0 6 5 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b5d32at15 : Covered 0 6 5 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b5 : Covered 0 6 5 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b5d32at1
    packet0b5d32at3)
    (halves (by decide)
    packet0b5d32at5
    packet0b5d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b5d32at9
    packet0b5d32at11)
    (halves (by decide)
    packet0b5d32at13
    packet0b5d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d32at1 : Covered 0 6 7 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d32at3 : Covered 0 6 7 3 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d32at5 : Covered 0 6 7 5 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d32at7 : Covered 0 6 7 7 32 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d64at17 : Covered 0 6 7 17 64 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d64at19 : Covered 0 6 7 19 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d64at21 : Covered 0 6 7 21 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d64at23 : Covered 0 6 7 23 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d64at25 : Covered 0 6 7 25 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d64at27 : Covered 0 6 7 27 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d64at29 : Covered 0 6 7 29 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b7d64at31 : Covered 0 6 7 31 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b7 : Covered 0 6 7 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b7d32at1
    packet0b7d32at3)
    (halves (by decide)
    packet0b7d32at5
    packet0b7d32at7))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b7d64at17
    packet0b7d64at19)
    (halves (by decide)
    packet0b7d64at21
    packet0b7d64at23))
    (halves (by decide)
    (halves (by decide)
    packet0b7d64at25
    packet0b7d64at27)
    (halves (by decide)
    packet0b7d64at29
    packet0b7d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b9d32at1 : Covered 0 6 9 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b9d32at3 : Covered 0 6 9 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b9d32at5 : Covered 0 6 9 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b9d32at7 : Covered 0 6 9 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b9d32at9 : Covered 0 6 9 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b9d32at11 : Covered 0 6 9 11 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b9d32at13 : Covered 0 6 9 13 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b9d32at15 : Covered 0 6 9 15 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b9 : Covered 0 6 9 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b9d32at1
    packet0b9d32at3)
    (halves (by decide)
    packet0b9d32at5
    packet0b9d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b9d32at9
    packet0b9d32at11)
    (halves (by decide)
    packet0b9d32at13
    packet0b9d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b11d32at1 : Covered 0 6 11 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b11d32at3 : Covered 0 6 11 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b11d32at5 : Covered 0 6 11 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b11d32at7 : Covered 0 6 11 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b11d32at9 : Covered 0 6 11 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b11d32at11 : Covered 0 6 11 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b11d32at13 : Covered 0 6 11 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b11d32at15 : Covered 0 6 11 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b11 : Covered 0 6 11 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b11d32at1
    packet0b11d32at3)
    (halves (by decide)
    packet0b11d32at5
    packet0b11d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b11d32at9
    packet0b11d32at11)
    (halves (by decide)
    packet0b11d32at13
    packet0b11d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b13d32at1 : Covered 0 6 13 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b13d32at3 : Covered 0 6 13 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b13d16at3 : Covered 0 6 13 3 16 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b13d16at5 : Covered 0 6 13 5 16 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b13d32at13 : Covered 0 6 13 13 32 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b13d32at15 : Covered 0 6 13 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b13 : Covered 0 6 13 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b13d32at1
    packet0b13d32at3)
    packet0b13d16at3)
    (halves (by decide)
    packet0b13d16at5
    (halves (by decide)
    packet0b13d32at13
    packet0b13d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b15d32at1 : Covered 0 6 15 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b15d32at3 : Covered 0 6 15 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b15d32at5 : Covered 0 6 15 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b15d32at7 : Covered 0 6 15 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b15d32at9 : Covered 0 6 15 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b15d32at11 : Covered 0 6 15 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b15d32at13 : Covered 0 6 15 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b15d32at15 : Covered 0 6 15 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b15 : Covered 0 6 15 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b15d32at1
    packet0b15d32at3)
    (halves (by decide)
    packet0b15d32at5
    packet0b15d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b15d32at9
    packet0b15d32at11)
    (halves (by decide)
    packet0b15d32at13
    packet0b15d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b17d32at1 : Covered 0 6 17 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b17d32at3 : Covered 0 6 17 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b17d16at3 : Covered 0 6 17 3 16 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b17d16at5 : Covered 0 6 17 5 16 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b17d16at7 : Covered 0 6 17 7 16 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b17 : Covered 0 6 17 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b17d32at1
    packet0b17d32at3)
    packet0b17d16at3)
    (halves (by decide)
    packet0b17d16at5
    packet0b17d16at7))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d32at1 : Covered 0 6 19 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d64at5 : Covered 0 6 19 5 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d64at7 : Covered 0 6 19 7 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d64at9 : Covered 0 6 19 9 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d64at11 : Covered 0 6 19 11 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d32at7 : Covered 0 6 19 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d32at9 : Covered 0 6 19 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d32at11 : Covered 0 6 19 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d32at13 : Covered 0 6 19 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b19d32at15 : Covered 0 6 19 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b19 : Covered 0 6 19 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b19d32at1
    (halves (by decide)
    packet0b19d64at5
    packet0b19d64at7))
    (halves (by decide)
    (halves (by decide)
    packet0b19d64at9
    packet0b19d64at11)
    packet0b19d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b19d32at9
    packet0b19d32at11)
    (halves (by decide)
    packet0b19d32at13
    packet0b19d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at1 : Covered 0 6 21 1 128 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at3 : Covered 0 6 21 3 128 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at5 : Covered 0 6 21 5 128 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at7 : Covered 0 6 21 7 128 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at9 : Covered 0 6 21 9 128 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at11 : Covered 0 6 21 11 128 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at25 : Covered 0 6 21 25 256 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at27 : Covered 0 6 21 27 256 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at29 : Covered 0 6 21 29 256 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at31 : Covered 0 6 21 31 256 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at33 : Covered 0 6 21 33 256 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at69 : Covered 0 6 21 69 512 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at71 : Covered 0 6 21 71 512 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at73 : Covered 0 6 21 73 512 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at75 : Covered 0 6 21 75 512 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at153 : Covered 0 6 21 153 1024 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at155 : Covered 0 6 21 155 1024 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at157 : Covered 0 6 21 157 1024 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at159 : Covered 0 6 21 159 1024 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at321 : Covered 0 6 21 321 2048 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at323 : Covered 0 6 21 323 2048 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at325 : Covered 0 6 21 325 2048 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at327 : Covered 0 6 21 327 2048 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at657 : Covered 0 6 21 657 4096 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at659 : Covered 0 6 21 659 4096 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at661 : Covered 0 6 21 661 4096 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at663 : Covered 0 6 21 663 4096 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at665 : Covered 0 6 21 665 4096 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d8192at1333 : Covered 0 6 21 1333 8192 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d8192at1335 : Covered 0 6 21 1335 8192 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d8192at1337 : Covered 0 6 21 1337 8192 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d8192at1339 : Covered 0 6 21 1339 8192 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d8192at1341 : Covered 0 6 21 1341 8192 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d8192at1343 : Covered 0 6 21 1343 8192 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at673 : Covered 0 6 21 673 4096 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at675 : Covered 0 6 21 675 4096 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at677 : Covered 0 6 21 677 4096 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at679 : Covered 0 6 21 679 4096 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at681 : Covered 0 6 21 681 4096 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at683 : Covered 0 6 21 683 4096 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at685 : Covered 0 6 21 685 4096 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d4096at687 : Covered 0 6 21 687 4096 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at345 : Covered 0 6 21 345 2048 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at347 : Covered 0 6 21 347 2048 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at349 : Covered 0 6 21 349 2048 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at351 : Covered 0 6 21 351 2048 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at353 : Covered 0 6 21 353 2048 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at355 : Covered 0 6 21 355 2048 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at357 : Covered 0 6 21 357 2048 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d2048at359 : Covered 0 6 21 359 2048 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at181 : Covered 0 6 21 181 1024 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at183 : Covered 0 6 21 183 1024 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at185 : Covered 0 6 21 185 1024 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at187 : Covered 0 6 21 187 1024 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at189 : Covered 0 6 21 189 1024 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at191 : Covered 0 6 21 191 1024 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at193 : Covered 0 6 21 193 1024 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d1024at195 : Covered 0 6 21 195 1024 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at99 : Covered 0 6 21 99 512 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at101 : Covered 0 6 21 101 512 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at103 : Covered 0 6 21 103 512 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at105 : Covered 0 6 21 105 512 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at107 : Covered 0 6 21 107 512 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at109 : Covered 0 6 21 109 512 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d512at111 : Covered 0 6 21 111 512 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at57 : Covered 0 6 21 57 256 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at59 : Covered 0 6 21 59 256 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at61 : Covered 0 6 21 61 256 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at63 : Covered 0 6 21 63 256 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at65 : Covered 0 6 21 65 256 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d256at67 : Covered 0 6 21 67 256 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at35 : Covered 0 6 21 35 128 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at37 : Covered 0 6 21 37 128 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at39 : Covered 0 6 21 39 128 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at41 : Covered 0 6 21 41 128 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at43 : Covered 0 6 21 43 128 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at45 : Covered 0 6 21 45 128 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d128at47 : Covered 0 6 21 47 128 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d64at25 : Covered 0 6 21 25 64 :=
  leaf 3 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d64at27 : Covered 0 6 21 27 64 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d64at29 : Covered 0 6 21 29 64 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b21d64at31 : Covered 0 6 21 31 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b21 : Covered 0 6 21 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b21d128at1
    packet0b21d128at3)
    (halves (by decide)
    packet0b21d128at5
    packet0b21d128at7))
    (halves (by decide)
    (halves (by decide)
    packet0b21d128at9
    packet0b21d128at11)
    (halves (by decide)
    (halves (by decide)
    packet0b21d256at25
    packet0b21d256at27)
    (halves (by decide)
    packet0b21d256at29
    packet0b21d256at31))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b21d256at33
    (halves (by decide)
    packet0b21d512at69
    packet0b21d512at71))
    (halves (by decide)
    (halves (by decide)
    packet0b21d512at73
    packet0b21d512at75)
    (halves (by decide)
    (halves (by decide)
    packet0b21d1024at153
    packet0b21d1024at155)
    (halves (by decide)
    packet0b21d1024at157
    packet0b21d1024at159))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b21d2048at321
    packet0b21d2048at323)
    (halves (by decide)
    packet0b21d2048at325
    packet0b21d2048at327))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b21d4096at657
    packet0b21d4096at659)
    (halves (by decide)
    packet0b21d4096at661
    packet0b21d4096at663))
    (halves (by decide)
    (halves (by decide)
    packet0b21d4096at665
    (halves (by decide)
    packet0b21d8192at1333
    packet0b21d8192at1335))
    (halves (by decide)
    (halves (by decide)
    packet0b21d8192at1337
    packet0b21d8192at1339)
    (halves (by decide)
    packet0b21d8192at1341
    packet0b21d8192at1343)))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b21d4096at673
    packet0b21d4096at675)
    (halves (by decide)
    packet0b21d4096at677
    packet0b21d4096at679))
    (halves (by decide)
    (halves (by decide)
    packet0b21d4096at681
    packet0b21d4096at683)
    (halves (by decide)
    packet0b21d4096at685
    packet0b21d4096at687)))
    (halves (by decide)
    (halves (by decide)
    packet0b21d2048at345
    packet0b21d2048at347)
    (halves (by decide)
    packet0b21d2048at349
    packet0b21d2048at351))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b21d2048at353
    packet0b21d2048at355)
    (halves (by decide)
    packet0b21d2048at357
    packet0b21d2048at359))
    (halves (by decide)
    packet0b21d1024at181
    packet0b21d1024at183))
    (halves (by decide)
    (halves (by decide)
    packet0b21d1024at185
    packet0b21d1024at187)
    (halves (by decide)
    packet0b21d1024at189
    packet0b21d1024at191)))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b21d1024at193
    packet0b21d1024at195)
    packet0b21d512at99)
    (halves (by decide)
    packet0b21d512at101
    packet0b21d512at103))
    (halves (by decide)
    (halves (by decide)
    packet0b21d512at105
    packet0b21d512at107)
    (halves (by decide)
    packet0b21d512at109
    packet0b21d512at111)))
    (halves (by decide)
    (halves (by decide)
    packet0b21d256at57
    packet0b21d256at59)
    (halves (by decide)
    packet0b21d256at61
    packet0b21d256at63)))))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b21d256at65
    packet0b21d256at67)
    packet0b21d128at35)
    (halves (by decide)
    packet0b21d128at37
    packet0b21d128at39))
    (halves (by decide)
    (halves (by decide)
    packet0b21d128at41
    packet0b21d128at43)
    (halves (by decide)
    packet0b21d128at45
    packet0b21d128at47)))
    (halves (by decide)
    (halves (by decide)
    packet0b21d64at25
    packet0b21d64at27)
    (halves (by decide)
    packet0b21d64at29
    packet0b21d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b23d32at1 : Covered 0 6 23 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b23d32at3 : Covered 0 6 23 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b23d32at5 : Covered 0 6 23 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b23d32at7 : Covered 0 6 23 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b23d32at9 : Covered 0 6 23 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b23d32at11 : Covered 0 6 23 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b23d32at13 : Covered 0 6 23 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b23d32at15 : Covered 0 6 23 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b23 : Covered 0 6 23 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b23d32at1
    packet0b23d32at3)
    (halves (by decide)
    packet0b23d32at5
    packet0b23d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b23d32at9
    packet0b23d32at11)
    (halves (by decide)
    packet0b23d32at13
    packet0b23d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b25d32at1 : Covered 0 6 25 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b25d32at3 : Covered 0 6 25 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b25d32at5 : Covered 0 6 25 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b25d32at7 : Covered 0 6 25 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b25d32at9 : Covered 0 6 25 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b25d32at11 : Covered 0 6 25 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b25d32at13 : Covered 0 6 25 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b25d32at15 : Covered 0 6 25 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b25 : Covered 0 6 25 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b25d32at1
    packet0b25d32at3)
    (halves (by decide)
    packet0b25d32at5
    packet0b25d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b25d32at9
    packet0b25d32at11)
    (halves (by decide)
    packet0b25d32at13
    packet0b25d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b27d64at1 : Covered 0 6 27 1 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b27d64at3 : Covered 0 6 27 3 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b27d32at3 : Covered 0 6 27 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b27d32at5 : Covered 0 6 27 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b27d32at7 : Covered 0 6 27 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b27d32at9 : Covered 0 6 27 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b27d32at11 : Covered 0 6 27 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b27d32at13 : Covered 0 6 27 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b27d32at15 : Covered 0 6 27 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b27 : Covered 0 6 27 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b27d64at1
    packet0b27d64at3)
    packet0b27d32at3)
    (halves (by decide)
    packet0b27d32at5
    packet0b27d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b27d32at9
    packet0b27d32at11)
    (halves (by decide)
    packet0b27d32at13
    packet0b27d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b29d32at1 : Covered 0 6 29 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b29d32at3 : Covered 0 6 29 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b29d32at5 : Covered 0 6 29 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b29d32at7 : Covered 0 6 29 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b29d16at5 : Covered 0 6 29 5 16 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b29d16at7 : Covered 0 6 29 7 16 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b29 : Covered 0 6 29 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b29d32at1
    packet0b29d32at3)
    (halves (by decide)
    packet0b29d32at5
    packet0b29d32at7))
    (halves (by decide)
    packet0b29d16at5
    packet0b29d16at7))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b31d32at1 : Covered 0 6 31 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b31d32at3 : Covered 0 6 31 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b31d32at5 : Covered 0 6 31 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b31d32at7 : Covered 0 6 31 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b31d32at9 : Covered 0 6 31 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b31d32at11 : Covered 0 6 31 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b31d32at13 : Covered 0 6 31 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b31d64at29 : Covered 0 6 31 29 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b31d64at31 : Covered 0 6 31 31 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b31 : Covered 0 6 31 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b31d32at1
    packet0b31d32at3)
    (halves (by decide)
    packet0b31d32at5
    packet0b31d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b31d32at9
    packet0b31d32at11)
    (halves (by decide)
    packet0b31d32at13
    (halves (by decide)
    packet0b31d64at29
    packet0b31d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b33d32at1 : Covered 0 6 33 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b33d32at3 : Covered 0 6 33 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b33d32at5 : Covered 0 6 33 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b33d32at7 : Covered 0 6 33 7 32 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b33d16at5 : Covered 0 6 33 5 16 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b33d16at7 : Covered 0 6 33 7 16 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b33 : Covered 0 6 33 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b33d32at1
    packet0b33d32at3)
    (halves (by decide)
    packet0b33d32at5
    packet0b33d32at7))
    (halves (by decide)
    packet0b33d16at5
    packet0b33d16at7))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d32at1 : Covered 0 6 35 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d32at3 : Covered 0 6 35 3 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d32at5 : Covered 0 6 35 5 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at13 : Covered 0 6 35 13 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at15 : Covered 0 6 35 15 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at17 : Covered 0 6 35 17 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at19 : Covered 0 6 35 19 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at21 : Covered 0 6 35 21 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at23 : Covered 0 6 35 23 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at25 : Covered 0 6 35 25 64 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at27 : Covered 0 6 35 27 64 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at29 : Covered 0 6 35 29 64 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b35d64at31 : Covered 0 6 35 31 64 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b35 : Covered 0 6 35 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b35d32at1
    packet0b35d32at3)
    (halves (by decide)
    packet0b35d32at5
    (halves (by decide)
    packet0b35d64at13
    packet0b35d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b35d64at17
    packet0b35d64at19)
    (halves (by decide)
    packet0b35d64at21
    packet0b35d64at23))
    (halves (by decide)
    (halves (by decide)
    packet0b35d64at25
    packet0b35d64at27)
    (halves (by decide)
    packet0b35d64at29
    packet0b35d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b37d64at1 : Covered 0 6 37 1 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b37d64at3 : Covered 0 6 37 3 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b37d32at3 : Covered 0 6 37 3 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b37d32at5 : Covered 0 6 37 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b37d32at7 : Covered 0 6 37 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b37d32at9 : Covered 0 6 37 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b37d32at11 : Covered 0 6 37 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b37d32at13 : Covered 0 6 37 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b37d32at15 : Covered 0 6 37 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b37 : Covered 0 6 37 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b37d64at1
    packet0b37d64at3)
    packet0b37d32at3)
    (halves (by decide)
    packet0b37d32at5
    packet0b37d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b37d32at9
    packet0b37d32at11)
    (halves (by decide)
    packet0b37d32at13
    packet0b37d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b39d32at1 : Covered 0 6 39 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b39d32at3 : Covered 0 6 39 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b39d32at5 : Covered 0 6 39 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b39d32at7 : Covered 0 6 39 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b39d32at9 : Covered 0 6 39 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b39d32at11 : Covered 0 6 39 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b39d32at13 : Covered 0 6 39 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b39d32at15 : Covered 0 6 39 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b39 : Covered 0 6 39 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b39d32at1
    packet0b39d32at3)
    (halves (by decide)
    packet0b39d32at5
    packet0b39d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b39d32at9
    packet0b39d32at11)
    (halves (by decide)
    packet0b39d32at13
    packet0b39d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b41d32at1 : Covered 0 6 41 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b41d32at3 : Covered 0 6 41 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b41d32at5 : Covered 0 6 41 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b41d32at7 : Covered 0 6 41 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b41d32at9 : Covered 0 6 41 9 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b41d32at11 : Covered 0 6 41 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b41d32at13 : Covered 0 6 41 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b41d32at15 : Covered 0 6 41 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b41 : Covered 0 6 41 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b41d32at1
    packet0b41d32at3)
    (halves (by decide)
    packet0b41d32at5
    packet0b41d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b41d32at9
    packet0b41d32at11)
    (halves (by decide)
    packet0b41d32at13
    packet0b41d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d64at1 : Covered 0 6 43 1 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d64at3 : Covered 0 6 43 3 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d64at5 : Covered 0 6 43 5 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d64at7 : Covered 0 6 43 7 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d32at5 : Covered 0 6 43 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d32at7 : Covered 0 6 43 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d32at9 : Covered 0 6 43 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d32at11 : Covered 0 6 43 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d32at13 : Covered 0 6 43 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b43d32at15 : Covered 0 6 43 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b43 : Covered 0 6 43 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b43d64at1
    packet0b43d64at3)
    (halves (by decide)
    packet0b43d64at5
    packet0b43d64at7))
    (halves (by decide)
    packet0b43d32at5
    packet0b43d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b43d32at9
    packet0b43d32at11)
    (halves (by decide)
    packet0b43d32at13
    packet0b43d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b45d32at1 : Covered 0 6 45 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b45d32at3 : Covered 0 6 45 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b45d16at3 : Covered 0 6 45 3 16 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b45d16at5 : Covered 0 6 45 5 16 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b45d32at13 : Covered 0 6 45 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b45d32at15 : Covered 0 6 45 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b45 : Covered 0 6 45 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b45d32at1
    packet0b45d32at3)
    packet0b45d16at3)
    (halves (by decide)
    packet0b45d16at5
    (halves (by decide)
    packet0b45d32at13
    packet0b45d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b47d32at1 : Covered 0 6 47 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b47d32at3 : Covered 0 6 47 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b47d32at5 : Covered 0 6 47 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b47d32at7 : Covered 0 6 47 7 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b47d32at9 : Covered 0 6 47 9 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b47d32at11 : Covered 0 6 47 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b47d32at13 : Covered 0 6 47 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b47d32at15 : Covered 0 6 47 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b47 : Covered 0 6 47 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b47d32at1
    packet0b47d32at3)
    (halves (by decide)
    packet0b47d32at5
    packet0b47d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b47d32at9
    packet0b47d32at11)
    (halves (by decide)
    packet0b47d32at13
    packet0b47d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b49d32at1 : Covered 0 6 49 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b49d32at3 : Covered 0 6 49 3 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b49d16at3 : Covered 0 6 49 3 16 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b49d16at5 : Covered 0 6 49 5 16 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b49d16at7 : Covered 0 6 49 7 16 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b49 : Covered 0 6 49 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b49d32at1
    packet0b49d32at3)
    packet0b49d16at3)
    (halves (by decide)
    packet0b49d16at5
    packet0b49d16at7))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d32at1 : Covered 0 6 51 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d32at3 : Covered 0 6 51 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d64at9 : Covered 0 6 51 9 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d64at11 : Covered 0 6 51 11 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d64at13 : Covered 0 6 51 13 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d64at15 : Covered 0 6 51 15 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d64at17 : Covered 0 6 51 17 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d64at19 : Covered 0 6 51 19 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d32at11 : Covered 0 6 51 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d32at13 : Covered 0 6 51 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b51d32at15 : Covered 0 6 51 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b51 : Covered 0 6 51 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b51d32at1
    packet0b51d32at3)
    (halves (by decide)
    (halves (by decide)
    packet0b51d64at9
    packet0b51d64at11)
    (halves (by decide)
    packet0b51d64at13
    packet0b51d64at15)))
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b51d64at17
    packet0b51d64at19)
    packet0b51d32at11)
    (halves (by decide)
    packet0b51d32at13
    packet0b51d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d64at1 : Covered 0 6 53 1 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d64at3 : Covered 0 6 53 3 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d64at5 : Covered 0 6 53 5 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d64at7 : Covered 0 6 53 7 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d64at9 : Covered 0 6 53 9 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d64at11 : Covered 0 6 53 11 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d32at7 : Covered 0 6 53 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d32at9 : Covered 0 6 53 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d32at11 : Covered 0 6 53 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d32at13 : Covered 0 6 53 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b53d32at15 : Covered 0 6 53 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b53 : Covered 0 6 53 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b53d64at1
    packet0b53d64at3)
    (halves (by decide)
    packet0b53d64at5
    packet0b53d64at7))
    (halves (by decide)
    (halves (by decide)
    packet0b53d64at9
    packet0b53d64at11)
    packet0b53d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b53d32at9
    packet0b53d32at11)
    (halves (by decide)
    packet0b53d32at13
    packet0b53d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d32at1 : Covered 0 6 55 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d32at3 : Covered 0 6 55 3 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d32at5 : Covered 0 6 55 5 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d32at7 : Covered 0 6 55 7 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d32at9 : Covered 0 6 55 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d32at11 : Covered 0 6 55 11 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d64at25 : Covered 0 6 55 25 64 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d64at27 : Covered 0 6 55 27 64 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d64at29 : Covered 0 6 55 29 64 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b55d64at31 : Covered 0 6 55 31 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b55 : Covered 0 6 55 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b55d32at1
    packet0b55d32at3)
    (halves (by decide)
    packet0b55d32at5
    packet0b55d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b55d32at9
    packet0b55d32at11)
    (halves (by decide)
    (halves (by decide)
    packet0b55d64at25
    packet0b55d64at27)
    (halves (by decide)
    packet0b55d64at29
    packet0b55d64at31))))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b57d32at1 : Covered 0 6 57 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b57d32at3 : Covered 0 6 57 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b57d32at5 : Covered 0 6 57 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b57d32at7 : Covered 0 6 57 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b57d32at9 : Covered 0 6 57 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b57d32at11 : Covered 0 6 57 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b57d32at13 : Covered 0 6 57 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b57d32at15 : Covered 0 6 57 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b57 : Covered 0 6 57 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b57d32at1
    packet0b57d32at3)
    (halves (by decide)
    packet0b57d32at5
    packet0b57d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b57d32at9
    packet0b57d32at11)
    (halves (by decide)
    packet0b57d32at13
    packet0b57d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d64at1 : Covered 0 6 59 1 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d64at3 : Covered 0 6 59 3 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d64at5 : Covered 0 6 59 5 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d64at7 : Covered 0 6 59 7 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d64at9 : Covered 0 6 59 9 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d64at11 : Covered 0 6 59 11 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d32at7 : Covered 0 6 59 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d32at9 : Covered 0 6 59 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d32at11 : Covered 0 6 59 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d32at13 : Covered 0 6 59 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b59d32at15 : Covered 0 6 59 15 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b59 : Covered 0 6 59 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b59d64at1
    packet0b59d64at3)
    (halves (by decide)
    packet0b59d64at5
    packet0b59d64at7))
    (halves (by decide)
    (halves (by decide)
    packet0b59d64at9
    packet0b59d64at11)
    packet0b59d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b59d32at9
    packet0b59d32at11)
    (halves (by decide)
    packet0b59d32at13
    packet0b59d32at15)))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b61d32at1 : Covered 0 6 61 1 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b61d32at3 : Covered 0 6 61 3 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b61d32at5 : Covered 0 6 61 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b61d32at7 : Covered 0 6 61 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b61d16at5 : Covered 0 6 61 5 16 :=
  leaf 4 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b61d16at7 : Covered 0 6 61 7 16 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b61 : Covered 0 6 61 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b61d32at1
    packet0b61d32at3)
    (halves (by decide)
    packet0b61d32at5
    packet0b61d32at7))
    (halves (by decide)
    packet0b61d16at5
    packet0b61d16at7))

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b63d32at1 : Covered 0 6 63 1 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b63d32at3 : Covered 0 6 63 3 32 :=
  leaf 5 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b63d32at5 : Covered 0 6 63 5 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b63d32at7 : Covered 0 6 63 7 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b63d32at9 : Covered 0 6 63 9 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b63d32at11 : Covered 0 6 63 11 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b63d32at13 : Covered 0 6 63 13 32 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b63d64at29 : Covered 0 6 63 29 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 3000000 in
-- Recompute the rounded coefficients and the joint prices of this interval.
private theorem packet0b63d64at31 : Covered 0 6 63 31 64 :=
  leaf 6 (by decide +kernel)

set_option maxHeartbeats 1500000 in
-- Assemble the exact bisections of a single angular interval.
private theorem cone0b63 : Covered 0 6 63 1 4 :=
  (halves (by decide)
    (halves (by decide)
    (halves (by decide)
    packet0b63d32at1
    packet0b63d32at3)
    (halves (by decide)
    packet0b63d32at5
    packet0b63d32at7))
    (halves (by decide)
    (halves (by decide)
    packet0b63d32at9
    packet0b63d32at11)
    (halves (by decide)
    packet0b63d32at13
    (halves (by decide)
    packet0b63d64at29
    packet0b63d64at31))))

theorem lift0 : Lifts 0 6 := by
  refine ⟨by decide,by decide,?_⟩
  intro i hi
  change i < 32 at hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
      i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨
      i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨
      i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact cone0b1
  · exact cone0b3
  · exact cone0b5
  · exact cone0b7
  · exact cone0b9
  · exact cone0b11
  · exact cone0b13
  · exact cone0b15
  · exact cone0b17
  · exact cone0b19
  · exact cone0b21
  · exact cone0b23
  · exact cone0b25
  · exact cone0b27
  · exact cone0b29
  · exact cone0b31
  · exact cone0b33
  · exact cone0b35
  · exact cone0b37
  · exact cone0b39
  · exact cone0b41
  · exact cone0b43
  · exact cone0b45
  · exact cone0b47
  · exact cone0b49
  · exact cone0b51
  · exact cone0b53
  · exact cone0b55
  · exact cone0b57
  · exact cone0b59
  · exact cone0b61
  · exact cone0b63

end CollatzLocal.Narrow.PowerLocal
end
