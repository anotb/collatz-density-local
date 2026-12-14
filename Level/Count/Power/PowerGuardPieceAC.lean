module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 33, 34, 35, 36 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L1D512M1 : Mask (Guard 128 52) 33 1 512 65535 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 31 0x4891224489122448912244891224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L3D512M1 : Mask (Guard 128 52) 33 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 30 0x4891224489122448912244891224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L3D256M1 : Mask (Guard 128 52) 33 3 256 65535 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 30 0x4a952244a952244a952244a95224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L3D128M1 : Mask (Guard 128 52) 33 3 128 8192 :=
  Bank.cover (T := guardL3D128) guardL3D128Ready 29 0x1300000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L5D256M1 : Mask (Guard 128 52) 33 5 256 57343 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 29 0x4a940244a952244a952244a95224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L7D256M1 : Mask (Guard 128 52) 33 7 256 57343 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 29 0x4890024489122448912244891224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L5D128M1 : Mask (Guard 128 52) 33 5 128 65535 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 29 0x4a952244a952244a952244a95224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L7D128M1 : Mask (Guard 128 52) 33 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 28 0x4a952244a952244a952244a95224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L5D64M1 : Mask (Guard 128 52) 33 5 64 13299 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 28 0x12a600013254c992a60001325
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L9D128M1 : Mask (Guard 128 52) 33 9 128 52236 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 28 0x468c000468c0000000000468c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L11D128M1 : Mask (Guard 128 52) 33 11 128 52236 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 28 0x4488000448800000000004488000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L7D64M1 : Mask (Guard 128 52) 33 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 28 0x4891224489122448912244891224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L9D64M1 : Mask (Guard 128 52) 33 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 27 0x468d1a3468d1a3468d1a3468d1a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L11D64M1 : Mask (Guard 128 52) 33 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 27 0x4489122448912244891224489122
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L7D32M1 : Mask (Guard 128 52) 33 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 27 0x4a952244a952244a952244a95224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L9D32M1 : Mask (Guard 128 52) 33 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 27 0x4489122448912244891224489122
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L11D32M1 : Mask (Guard 128 52) 33 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 27 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L13D32M1 : Mask (Guard 128 52) 33 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 26 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU33L15D32M1 : Mask (Guard 128 52) 33 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 26 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face33 : Face (Guard 128 52) 33 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    guardU33L1D512M1
    guardU33L3D512M1)
    guardU33L3D256M1)
    (Mask.merge (m := 65535) guardU33L3D128M1
    (Mask.halves (l := 3) (d := 128) (m := 57343) (by decide)
    guardU33L5D256M1
    guardU33L7D256M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    guardU33L5D128M1
    guardU33L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU33L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 52236) (by decide)
    guardU33L9D128M1
    guardU33L11D128M1) (by decide +kernel))
    guardU33L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU33L9D64M1
    guardU33L11D64M1)
    guardU33L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU33L9D32M1
    guardU33L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU33L13D32M1
    guardU33L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L1D512M1 : Mask (Guard 128 52) 34 1 512 65535 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 31 0x4c992a54c992a54c992a54c992a5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L3D512M1 : Mask (Guard 128 52) 34 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 31 0x4a952a54a952a54a952a54a952a5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L3D256M2 : Mask (Guard 128 52) 34 3 256 20821 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 30 0x9d3264e013264e9d3264e9d326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L3D256M3 : Mask (Guard 128 52) 34 3 256 10922 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 30 0x9d3264e013264e9d3264e9d326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L5D512M1 : Mask (Guard 128 52) 34 5 512 33792 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 30 0x4a00000009400000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L7D512M1 : Mask (Guard 128 52) 34 7 512 33792 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 30 0x4800000009000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L3D128M1 : Mask (Guard 128 52) 34 3 128 8976 :=
  Bank.cover (T := guardL3D128) guardL3D128Ready 30 0x138000013a700000270000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L5D256M1 : Mask (Guard 128 52) 34 5 256 56559 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 30 0x4c980254c980004c992804c992a5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L7D256M1 : Mask (Guard 128 52) 34 7 256 56559 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 30 0x4890024489000048912004891224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L5D128M1 : Mask (Guard 128 52) 34 5 128 16383 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 29 0x12a54e9d2a54e9d2a54e9d2a5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L9D256M1 : Mask (Guard 128 52) 34 9 256 49152 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 29 0x4a94000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L11D256M1 : Mask (Guard 128 52) 34 11 256 49152 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 29 0x4890000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L7D128M1 : Mask (Guard 128 52) 34 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 29 0x4c952a54c952a54c952a54c952a5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L5D64M1 : Mask (Guard 128 52) 34 5 64 13311 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 29 0x132600013264e9d3264e9d326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L9D128M1 : Mask (Guard 128 52) 34 9 128 52224 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 29 0x4890000489000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L11D128M1 : Mask (Guard 128 52) 34 11 128 52224 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 29 0x468c000468c00000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L7D64M1 : Mask (Guard 128 52) 34 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 28 0x4c992a54c992a54c992a54c992a5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L9D64M1 : Mask (Guard 128 52) 34 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 28 0x468d1a3468d1a3468d1a3468d1a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L11D64M1 : Mask (Guard 128 52) 34 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 28 0x468d1a3468d1a3468d1a3468d1a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L7D32M1 : Mask (Guard 128 52) 34 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 28 0x4a912a44a912a44a912a44a912a4
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L9D32M1 : Mask (Guard 128 52) 34 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 27 0x468d1a3468d1a3468d1a3468d1a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L11D32M1 : Mask (Guard 128 52) 34 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 27 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L13D32M1 : Mask (Guard 128 52) 34 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 27 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU34L15D32M1 : Mask (Guard 128 52) 34 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 27 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face34 : Face (Guard 128 52) 34 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    guardU34L1D512M1
    guardU34L3D512M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 31743)
    guardU34L3D256M2
    guardU34L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 33792) (by decide)
    guardU34L5D512M1
    guardU34L7D512M1) (by decide +kernel)))
    (Mask.merge (m := 65535) guardU34L3D128M1
    (Mask.halves (l := 3) (d := 128) (m := 56559) (by decide)
    guardU34L5D256M1
    guardU34L7D256M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU34L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 49152) (by decide)
    guardU34L9D256M1
    guardU34L11D256M1) (by decide +kernel))
    guardU34L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU34L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 52224) (by decide)
    guardU34L9D128M1
    guardU34L11D128M1) (by decide +kernel))
    guardU34L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU34L9D64M1
    guardU34L11D64M1)
    guardU34L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU34L9D32M1
    guardU34L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU34L13D32M1
    guardU34L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L1D512M1 : Mask (Guard 128 52) 35 1 512 65535 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 32 0x4e9d3264e9d3264e9d3264e9d326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L3D512M1 : Mask (Guard 128 52) 35 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 31 0x4e993264e993264e993264e99326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L3D256M1 : Mask (Guard 128 52) 35 3 256 65527 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 31 0x509d32650a1326509d32600a1326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L5D512M1 : Mask (Guard 128 52) 35 5 512 8 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 31 0x4c00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L7D512M1 : Mask (Guard 128 52) 35 7 512 8 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 31 0x4a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L5D256M1 : Mask (Guard 128 52) 35 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 30 0x4e9d3264ea13264e9d3264ea1326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L7D256M1 : Mask (Guard 128 52) 35 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 30 0x4c993264c993264c993264c99326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L5D128M1 : Mask (Guard 128 52) 35 5 128 64511 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 30 0x50a13264e0132650a13264ea1326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L9D256M1 : Mask (Guard 128 52) 35 9 256 1024 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 30 0x9400000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L11D256M1 : Mask (Guard 128 52) 35 11 256 1024 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 30 0x9400000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L7D128M1 : Mask (Guard 128 52) 35 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 30 0x4c993264c993264c993264c99326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L5D64M1 : Mask (Guard 128 52) 35 5 64 13105 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 29 0x13a7000142800013a70000028
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L9D128M1 : Mask (Guard 128 52) 35 9 128 52430 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 29 0x4a940004a940004a940004a95280
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L11D128M1 : Mask (Guard 128 52) 35 11 128 52430 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 29 0x4a940004a940004a940004a95280
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L7D64M1 : Mask (Guard 128 52) 35 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 29 0x4e993264e993264e993264e99326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L9D64M1 : Mask (Guard 128 52) 35 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 29 0x4891224489122448912244891224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L11D64M1 : Mask (Guard 128 52) 35 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 29 0x4891224489122448912244891224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L7D32M1 : Mask (Guard 128 52) 35 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 28 0x4e9d3264e9d3264e9d3264e9d326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L9D32M1 : Mask (Guard 128 52) 35 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 28 0x4891224489122448912244891224
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L11D32M1 : Mask (Guard 128 52) 35 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 28 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L13D32M1 : Mask (Guard 128 52) 35 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 28 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU35L15D32M1 : Mask (Guard 128 52) 35 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 28 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face35 : Face (Guard 128 52) 35 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    guardU35L1D512M1
    guardU35L3D512M1)
    (Mask.merge (m := 65535) guardU35L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 8) (by decide)
    guardU35L5D512M1
    guardU35L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU35L5D256M1
    guardU35L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU35L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 1024) (by decide)
    guardU35L9D256M1
    guardU35L11D256M1) (by decide +kernel))
    guardU35L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU35L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 52430) (by decide)
    guardU35L9D128M1
    guardU35L11D128M1) (by decide +kernel))
    guardU35L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU35L9D64M1
    guardU35L11D64M1)
    guardU35L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU35L9D32M1
    guardU35L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU35L13D32M1
    guardU35L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L1D512M1 : Mask (Guard 128 52) 36 1 512 65535 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 33 0x509d3a7509d3a7509d3a7509d3a7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L3D512M1 : Mask (Guard 128 52) 36 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 32 0x4e9d3a74e9d3a74e9d3a74e9d3a7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L3D256M2 : Mask (Guard 128 52) 36 3 256 20757 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 31 0x52a54295201428000142900a5428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L3D256M3 : Mask (Guard 128 52) 36 3 256 43554 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 31 0x52a54295201428000142900a5428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L5D512M1 : Mask (Guard 128 52) 36 5 512 1224 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 32 0x980004c980004c00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L7D512M1 : Mask (Guard 128 52) 36 7 512 1224 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 31 0x9c0004e9c0004e00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L3D128M1 : Mask (Guard 128 52) 36 3 128 2 :=
  Bank.cover (T := guardL3D128) guardL3D128Ready 31 0x1480
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L5D256M1 : Mask (Guard 128 52) 36 5 256 65533 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 31 0x50a13a750a13a750a13a750a0027
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L7D256M1 : Mask (Guard 128 52) 36 7 256 65533 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 31 0x4e9d3a74e9d3a74e9d3a74e9c027
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L5D128M2 : Mask (Guard 128 52) 36 5 128 20757 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 30 0xa54285201428520142800a5428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L5D128M3 : Mask (Guard 128 52) 36 5 128 10914 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 30 0xa54285201428520142800a5428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L9D256M1 : Mask (Guard 128 52) 36 9 256 33864 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 31 0x4c00000009800000980004c00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L11D256M1 : Mask (Guard 128 52) 36 11 256 33864 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 30 0x4c00000009800000980004c00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L7D128M1 : Mask (Guard 128 52) 36 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 30 0x50a13a750a13a750a13a750a13a7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L5D64M2 : Mask (Guard 128 52) 36 5 64 4373 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 30 0x14285201429520142800a5429
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L5D64M3 : Mask (Guard 128 52) 36 5 64 10914 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 30 0x14285201429520142800a5429
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L9D128M1 : Mask (Guard 128 52) 36 9 128 50248 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 30 0x4c98000009800000980004c00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L11D128M1 : Mask (Guard 128 52) 36 11 128 50248 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 30 0x4a94000009400000940004a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L7D64M1 : Mask (Guard 128 52) 36 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 30 0x4e993a64e993a64e993a64e993a6
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L9D64M1 : Mask (Guard 128 52) 36 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 29 0x4c993264c993264c993264c99326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L11D64M1 : Mask (Guard 128 52) 36 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 29 0x4a952a54a952a54a952a54a952a5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L7D32M1 : Mask (Guard 128 52) 36 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 29 0x4e9d3a74e9d3a74e9d3a74e9d3a7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L9D32M1 : Mask (Guard 128 52) 36 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 29 0x4a952a54a952a54a952a54a952a5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L11D32M1 : Mask (Guard 128 52) 36 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 29 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L13D32M1 : Mask (Guard 128 52) 36 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 28 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU36L15D32M1 : Mask (Guard 128 52) 36 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 28 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face36 : Face (Guard 128 52) 36 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    guardU36L1D512M1
    guardU36L3D512M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 64311)
    guardU36L3D256M2
    guardU36L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 1224) (by decide)
    guardU36L5D512M1
    guardU36L7D512M1) (by decide +kernel)))
    (Mask.merge (m := 65535) guardU36L3D128M1
    (Mask.halves (l := 3) (d := 128) (m := 65533) (by decide)
    guardU36L5D256M1
    guardU36L7D256M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 31671)
    guardU36L5D128M2
    guardU36L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 33864) (by decide)
    guardU36L9D256M1
    guardU36L11D256M1) (by decide +kernel))
    guardU36L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 15287)
    guardU36L5D64M2
    guardU36L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 50248) (by decide)
    guardU36L9D128M1
    guardU36L11D128M1) (by decide +kernel))
    guardU36L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU36L9D64M1
    guardU36L11D64M1)
    guardU36L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU36L9D32M1
    guardU36L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU36L13D32M1
    guardU36L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
