module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 37, 38, 39 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L1D512M1 : Mask (Guard 128 52) 37 1 512 65339 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 33 0x54a94a952a94a900014a952014a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L1D1024M1 : Mask (Guard 128 52) 37 1 1024 196 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 34 0x4e9c000009c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L3D1024M1 : Mask (Guard 128 52) 37 3 1024 196 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 33 0x4e9c000009c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L3D512M1 : Mask (Guard 128 52) 37 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 33 0x50a142850a142850a142850a1428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L3D256M2 : Mask (Guard 128 52) 37 3 256 21781 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 32 0x54a94a954a94a954014a900a94a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L3D256M3 : Mask (Guard 128 52) 37 3 256 43682 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 32 0x54a94a954a94a954014a900a94a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L5D512M1 : Mask (Guard 128 52) 37 5 512 72 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 32 0xa00005000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L7D512M1 : Mask (Guard 128 52) 37 7 512 72 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 32 0xa00005000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L5D256M1 : Mask (Guard 128 52) 37 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 32 0x52a542852a542852a542852a5428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L7D256M1 : Mask (Guard 128 52) 37 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 31 0x52a542852a542852a542852a5428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L5D128M1 : Mask (Guard 128 52) 37 5 128 64503 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 31 0x54a9428540142854a942800a9428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L9D256M1 : Mask (Guard 128 52) 37 9 256 1032 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 31 0xa000000000005000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L11D256M1 : Mask (Guard 128 52) 37 11 256 1032 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 31 0x9c00000000004e00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L7D128M1 : Mask (Guard 128 52) 37 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 31 0x50a142850a142850a142850a1428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L5D64M1 : Mask (Guard 128 52) 37 5 64 8978 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 30 0x1500000152a000002a0001500
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L9D128M1 : Mask (Guard 128 52) 37 9 128 56557 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 31 0x4e9c0274e9c0004e9d3804e9c027
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L11D128M1 : Mask (Guard 128 52) 37 11 128 56557 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 30 0x4e9c0274e9c0004e9d3804e9c027
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L7D64M1 : Mask (Guard 128 52) 37 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 30 0x52a542852a542852a542852a5428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L9D64M1 : Mask (Guard 128 52) 37 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 30 0x4c993264c993264c993264c99326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L11D64M1 : Mask (Guard 128 52) 37 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 30 0x4c993264c993264c993264c99326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L7D32M1 : Mask (Guard 128 52) 37 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 30 0x4e9d3a74e9d3a74e9d3a74e9d3a7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L9D32M1 : Mask (Guard 128 52) 37 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 29 0x4c993264c993264c993264c99326
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L11D32M1 : Mask (Guard 128 52) 37 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 29 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L13D32M1 : Mask (Guard 128 52) 37 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 29 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU37L15D32M1 : Mask (Guard 128 52) 37 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 29 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face37 : Face (Guard 128 52) 37 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU37L1D512M1
    (Mask.halves (l := 1) (d := 512) (m := 196) (by decide)
    guardU37L1D1024M1
    guardU37L3D1024M1) (by decide +kernel))
    guardU37L3D512M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 65463)
    guardU37L3D256M2
    guardU37L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 72) (by decide)
    guardU37L5D512M1
    guardU37L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU37L5D256M1
    guardU37L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU37L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 1032) (by decide)
    guardU37L9D256M1
    guardU37L11D256M1) (by decide +kernel))
    guardU37L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU37L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 56557) (by decide)
    guardU37L9D128M1
    guardU37L11D128M1) (by decide +kernel))
    guardU37L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU37L9D64M1
    guardU37L11D64M1)
    guardU37L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU37L9D32M1
    guardU37L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU37L13D32M1
    guardU37L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L1D512M1 : Mask (Guard 128 52) 38 1 512 65535 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 34 0x54a952a54a952a54a952a54a952a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L3D512M1 : Mask (Guard 128 52) 38 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 33 0x54a94a954a94a954a94a954a94a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L3D256M2 : Mask (Guard 128 52) 38 3 256 21781 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 33 0x56ad52a56ad52a000152a56ad52a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L3D256M3 : Mask (Guard 128 52) 38 3 256 43562 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 33 0x56ad52a56ad52a000152a56ad52a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L5D512M1 : Mask (Guard 128 52) 38 5 512 192 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 33 0x52a40000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L7D512M1 : Mask (Guard 128 52) 38 7 512 192 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 33 0x50a00000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L5D256M1 : Mask (Guard 128 52) 38 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 32 0x54a94a954a94a954a94a954a94a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L7D256M1 : Mask (Guard 128 52) 38 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 32 0x52a54a952a54a952a54a952a54a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L5D128M1 : Mask (Guard 128 52) 38 5 128 65535 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 32 0x54ad4a956ad4a954ad4a956ad4a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L7D128M1 : Mask (Guard 128 52) 38 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 31 0x54a94a954a94a954a94a954a94a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L5D64M2 : Mask (Guard 128 52) 38 5 64 20757 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 31 0xad5ab560152a00015ab00ad52a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L5D64M3 : Mask (Guard 128 52) 38 5 64 10786 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 31 0xad5ab560152a00015ab00ad52a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L9D128M1 : Mask (Guard 128 52) 38 9 128 33992 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 31 0x500000000a000050a00005000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L11D128M1 : Mask (Guard 128 52) 38 11 128 33992 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 31 0x500000000a000050a00005000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L7D64M1 : Mask (Guard 128 52) 38 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 31 0x52a54a952a54a952a54a952a54a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L9D64M1 : Mask (Guard 128 52) 38 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 31 0x4e9d3a74e9d3a74e9d3a74e9d3a7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L11D64M1 : Mask (Guard 128 52) 38 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 30 0x4e9d3a74e9d3a74e9d3a74e9d3a7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L7D32M1 : Mask (Guard 128 52) 38 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 30 0x54a94a954a94a954a94a954a94a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L9D32M1 : Mask (Guard 128 52) 38 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 30 0x4e9d3a74e9d3a74e9d3a74e9d3a7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L11D32M1 : Mask (Guard 128 52) 38 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 30 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L13D32M1 : Mask (Guard 128 52) 38 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 30 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU38L15D32M1 : Mask (Guard 128 52) 38 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 30 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face38 : Face (Guard 128 52) 38 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    guardU38L1D512M1
    guardU38L3D512M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 65343)
    guardU38L3D256M2
    guardU38L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 192) (by decide)
    guardU38L5D512M1
    guardU38L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU38L5D256M1
    guardU38L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    guardU38L5D128M1
    guardU38L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 31543)
    guardU38L5D64M2
    guardU38L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 33992) (by decide)
    guardU38L9D128M1
    guardU38L11D128M1) (by decide +kernel))
    guardU38L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU38L9D64M1
    guardU38L11D64M1)
    guardU38L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU38L9D32M1
    guardU38L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU38L13D32M1
    guardU38L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L1D512M1 : Mask (Guard 128 52) 39 1 512 65535 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 35 0x56ad52a56ad52a56ad52a56ad52a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L3D512M1 : Mask (Guard 128 52) 39 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 34 0x54ad52a54ad52a54ad52a54ad52a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L3D256M2 : Mask (Guard 128 52) 39 3 256 21521 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 33 0x58b15ab00b000000015ab000162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L3D256M3 : Mask (Guard 128 52) 39 3 256 40994 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 33 0x58b15ab00b000000015ab000162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L5D512M1 : Mask (Guard 128 52) 39 5 512 3020 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 34 0x540152a54a800054a8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L7D512M1 : Mask (Guard 128 52) 39 7 512 3020 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 33 0x540152a54a800054a8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L5D256M1 : Mask (Guard 128 52) 39 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 33 0x56ad52a56ad52a56ad52a56ad52a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L7D256M1 : Mask (Guard 128 52) 39 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 33 0x54a952a54a952a54a952a54a952a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L5D128M2 : Mask (Guard 128 52) 39 5 128 21781 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 32 0x58b15ab58b15ab00015ab00b15ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L5D128M3 : Mask (Guard 128 52) 39 5 128 43554 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 32 0x58b15ab58b15ab00015ab00b15ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L9D256M1 : Mask (Guard 128 52) 39 9 256 200 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 32 0x54a80005400000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L11D256M1 : Mask (Guard 128 52) 39 11 256 200 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 32 0x52a40005200000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L7D128M1 : Mask (Guard 128 52) 39 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 32 0x56ad52a56ad52a56ad52a56ad52a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L5D64M2 : Mask (Guard 128 52) 39 5 64 20757 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 32 0x58b15ab58015ab00015ab00b15ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L5D64M3 : Mask (Guard 128 52) 39 5 64 43554 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 32 0x58b15ab58015ab00015ab00b15ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L9D128M1 : Mask (Guard 128 52) 39 9 128 1224 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 32 0xa400052a40005200000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L11D128M1 : Mask (Guard 128 52) 39 11 128 1224 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 32 0xa000050a00005000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L7D64M1 : Mask (Guard 128 52) 39 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 31 0x56ad52a56ad52a56ad52a56ad52a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L9D64M1 : Mask (Guard 128 52) 39 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 31 0x52a54a952a54a952a54a952a54a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L11D64M1 : Mask (Guard 128 52) 39 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 31 0x50a142850a142850a142850a1428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L7D32M1 : Mask (Guard 128 52) 39 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 31 0x54a952a54a952a54a952a54a952a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L9D32M1 : Mask (Guard 128 52) 39 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 31 0x50a142850a142850a142850a1428
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L11D32M1 : Mask (Guard 128 52) 39 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 30 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L13D32M1 : Mask (Guard 128 52) 39 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 30 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU39L15D32M1 : Mask (Guard 128 52) 39 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 30 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face39 : Face (Guard 128 52) 39 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    guardU39L1D512M1
    guardU39L3D512M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 62515)
    guardU39L3D256M2
    guardU39L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 3020) (by decide)
    guardU39L5D512M1
    guardU39L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU39L5D256M1
    guardU39L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 65335)
    guardU39L5D128M2
    guardU39L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 200) (by decide)
    guardU39L9D256M1
    guardU39L11D256M1) (by decide +kernel))
    guardU39L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 64311)
    guardU39L5D64M2
    guardU39L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 1224) (by decide)
    guardU39L9D128M1
    guardU39L11D128M1) (by decide +kernel))
    guardU39L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU39L9D64M1
    guardU39L11D64M1)
    guardU39L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU39L9D32M1
    guardU39L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU39L13D32M1
    guardU39L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
