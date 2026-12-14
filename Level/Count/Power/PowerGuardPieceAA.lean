module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 23, 24, 25, 26, 27 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L1D256M1 : Mask (Guard 128 52) 23 1 256 65459 :=
  Bank.cover (T := guardL1D256) guardL1D256Ready 24 0x3670d9a3870d9a3600d9a0000d9a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L1D512M1 : Mask (Guard 128 52) 23 1 512 76 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 24 0x640003264000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L3D512M1 : Mask (Guard 128 52) 23 3 512 76 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 24 0x600003060000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L3D256M1 : Mask (Guard 128 52) 23 3 256 65527 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 23 0x366cd1a3870d1a366cd1a0070d1a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L5D512M1 : Mask (Guard 128 52) 23 5 512 8 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 23 0x3200000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L7D512M1 : Mask (Guard 128 52) 23 7 512 8 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 23 0x3200000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L3D128M1 : Mask (Guard 128 52) 23 3 128 2 :=
  Bank.cover (T := guardL3D128) guardL3D128Ready 23 0xe00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L5D256M1 : Mask (Guard 128 52) 23 5 256 65533 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 23 0x3668d1a3668d1a3668d1a366801a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L7D256M1 : Mask (Guard 128 52) 23 7 256 65533 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 23 0x3264c993264c993264c993264019
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L5D128M1 : Mask (Guard 128 52) 23 5 128 4915 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 22 0x1b0000d9c0000e1b0000d9c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L9D256M1 : Mask (Guard 128 52) 23 9 256 60620 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 22 0x346cd00346c000346c000346c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L11D256M1 : Mask (Guard 128 52) 23 11 256 60620 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 22 0x3264c80326400032640003264000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L7D128M1 : Mask (Guard 128 52) 23 7 128 64511 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 22 0x386cd1a3600d1a386cd1a3670d1a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L13D256M1 : Mask (Guard 128 52) 23 13 256 1024 :=
  Bank.cover (T := guardL13D256) guardL13D256Ready 22 0x6400000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L15D256M1 : Mask (Guard 128 52) 23 15 256 1024 :=
  Bank.cover (T := guardL15D256) guardL15D256Ready 22 0x6400000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L5D64M1 : Mask (Guard 128 52) 23 5 64 16 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 22 0x1c0000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L9D128M1 : Mask (Guard 128 52) 23 9 128 65519 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 22 0x3264c993264c993264c803264c99
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L11D128M1 : Mask (Guard 128 52) 23 11 128 65519 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 22 0x3264c993264c993264c803264c99
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L7D64M1 : Mask (Guard 128 52) 23 7 64 32767 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 22 0x6cd1a366cd1a386cd1a366cd1a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L13D128M1 : Mask (Guard 128 52) 23 13 128 32768 :=
  Bank.cover (T := guardL13D128) guardL13D128Ready 22 0x3000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L15D128M1 : Mask (Guard 128 52) 23 15 128 32768 :=
  Bank.cover (T := guardL15D128) guardL15D128Ready 22 0x3000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L9D64M1 : Mask (Guard 128 52) 23 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 22 0x3264c993264c993264c993264c99
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L11D64M1 : Mask (Guard 128 52) 23 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 22 0x3060c183060c183060c183060c18
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L7D32M1 : Mask (Guard 128 52) 23 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 22 0x3670d1a366cd1a3670d1a366cd1a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L9D32M1 : Mask (Guard 128 52) 23 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 22 0x3060c183060c183060c183060c18
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L11D32M1 : Mask (Guard 128 52) 23 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 22 0x183060c183060c183060c183060c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L13D32M1 : Mask (Guard 128 52) 23 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 22 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU23L15D32M1 : Mask (Guard 128 52) 23 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 22 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face23 : Face (Guard 128 52) 23 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU23L1D256M1
    (Mask.halves (l := 1) (d := 256) (m := 76) (by decide)
    guardU23L1D512M1
    guardU23L3D512M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU23L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 8) (by decide)
    guardU23L5D512M1
    guardU23L7D512M1) (by decide +kernel)))
    (Mask.merge (m := 65535) guardU23L3D128M1
    (Mask.halves (l := 3) (d := 128) (m := 65533) (by decide)
    guardU23L5D256M1
    guardU23L7D256M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU23L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 60620) (by decide)
    guardU23L9D256M1
    guardU23L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU23L7D128M1
    (Mask.halves (l := 7) (d := 128) (m := 1024) (by decide)
    guardU23L13D256M1
    guardU23L15D256M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU23L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 65519) (by decide)
    guardU23L9D128M1
    guardU23L11D128M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU23L7D64M1
    (Mask.halves (l := 7) (d := 64) (m := 32768) (by decide)
    guardU23L13D128M1
    guardU23L15D128M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU23L9D64M1
    guardU23L11D64M1)
    guardU23L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU23L9D32M1
    guardU23L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU23L13D32M1
    guardU23L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L1D256M1 : Mask (Guard 128 52) 24 1 256 32 :=
  Bank.cover (T := guardL1D256) guardL1D256Ready 24 0xe800000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L1D512M1 : Mask (Guard 128 52) 24 1 512 65503 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 25 0x3468d1a3468d1a346801a3468d1a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L3D512M1 : Mask (Guard 128 52) 24 3 512 65503 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 24 0x3468d1a3468d1a346801a3468d1a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L3D256M1 : Mask (Guard 128 52) 24 3 256 65535 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 24 0x3870d9b3870d9b3870d9b3870d9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L5D256M1 : Mask (Guard 128 52) 24 5 256 65527 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 23 0x3870d9b3a74d9b3870d9b0074d9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L9D512M1 : Mask (Guard 128 52) 24 9 512 8 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 24 0x3200000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L11D512M1 : Mask (Guard 128 52) 24 11 512 8 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 23 0x3400000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L7D256M1 : Mask (Guard 128 52) 24 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 23 0x3870d9b3870d9b3870d9b3870d9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L5D128M1 : Mask (Guard 128 52) 24 5 128 31735 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 23 0x74d9b3a00d9b3a74d9b0074d9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L9D256M1 : Mask (Guard 128 52) 24 9 256 33800 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 23 0x3400000006800000000003400000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L11D256M1 : Mask (Guard 128 52) 24 11 256 33800 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 23 0x3400000006800000000003400000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L7D128M1 : Mask (Guard 128 52) 24 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 23 0x3870d9b3870d9b3870d9b3870d9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L9D128M1 : Mask (Guard 128 52) 24 9 128 65535 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 22 0x3870d9b3874d9b3870d9b3874d9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L11D128M1 : Mask (Guard 128 52) 24 11 128 65535 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 22 0x3468d1a3468d1a3468d1a3468d1a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L7D64M1 : Mask (Guard 128 52) 24 7 64 15359 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 22 0xd9b3a00d9b3a74d9b3a74d9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L13D128M1 : Mask (Guard 128 52) 24 13 128 50176 :=
  Bank.cover (T := guardL13D128) guardL13D128Ready 22 0x3264000006400000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L15D128M1 : Mask (Guard 128 52) 24 15 128 50176 :=
  Bank.cover (T := guardL15D128) guardL15D128Ready 22 0x3264000006400000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L9D64M1 : Mask (Guard 128 52) 24 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 22 0x3468d1a3468d1a3468d1a3468d1a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L11D64M1 : Mask (Guard 128 52) 24 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 22 0x3264c993264c993264c993264c99
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L7D32M1 : Mask (Guard 128 52) 24 7 32 16383 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 22 0xd9b3a74d9b3a74d9b3a74d9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L13D64M1 : Mask (Guard 128 52) 24 13 64 49152 :=
  Bank.cover (T := guardL13D64) guardL13D64Ready 22 0x3264000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L15D64M1 : Mask (Guard 128 52) 24 15 64 49152 :=
  Bank.cover (T := guardL15D64) guardL15D64Ready 22 0x162c58b162c58b162c58b162c58b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L9D32M1 : Mask (Guard 128 52) 24 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 22 0x3264c993264c993264c993264c99
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L11D32M1 : Mask (Guard 128 52) 24 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 22 0x183060c183060c183060c183060c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L13D32M1 : Mask (Guard 128 52) 24 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 22 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU24L15D32M1 : Mask (Guard 128 52) 24 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 22 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face24 : Face (Guard 128 52) 24 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU24L1D256M1
    (Mask.halves (l := 1) (d := 256) (m := 65503) (by decide)
    guardU24L1D512M1
    guardU24L3D512M1) (by decide +kernel))
    guardU24L3D256M1)
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU24L5D256M1
    (Mask.halves (l := 5) (d := 256) (m := 8) (by decide)
    guardU24L9D512M1
    guardU24L11D512M1) (by decide +kernel))
    guardU24L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU24L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 33800) (by decide)
    guardU24L9D256M1
    guardU24L11D256M1) (by decide +kernel))
    guardU24L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 64) (m := 65535) (by decide)
    guardU24L9D128M1
    guardU24L11D128M1)
    (Mask.merge (m := 65535) guardU24L7D64M1
    (Mask.halves (l := 7) (d := 64) (m := 50176) (by decide)
    guardU24L13D128M1
    guardU24L15D128M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU24L9D64M1
    guardU24L11D64M1)
    (Mask.merge (m := 65535) guardU24L7D32M1
    (Mask.halves (l := 7) (d := 32) (m := 49152) (by decide)
    guardU24L13D64M1
    guardU24L15D64M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU24L9D32M1
    guardU24L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU24L13D32M1
    guardU24L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L1D256M1 : Mask (Guard 128 52) 25 1 256 4131 :=
  Bank.cover (T := guardL1D256) guardL1D256Ready 25 0x1e00000000000f000000f1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L1D512M1 : Mask (Guard 128 52) 25 1 512 61404 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 26 0x3468d003468d1a346801a3468000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L3D512M1 : Mask (Guard 128 52) 25 3 512 61404 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 25 0x366cd80366cd9b366c01b366c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L3D256M1 : Mask (Guard 128 52) 25 3 256 63283 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 24 0x3c78e1d0078e1d0000e1d0000e1d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L5D512M1 : Mask (Guard 128 52) 25 5 512 2252 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 25 0x3600000366c000366c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L7D512M1 : Mask (Guard 128 52) 25 7 512 2252 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 24 0x3600000366c000366c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L3D128M1 : Mask (Guard 128 52) 25 3 128 1 :=
  Bank.cover (T := guardL3D128) guardL3D128Ready 24 0x1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L5D256M1 : Mask (Guard 128 52) 25 5 256 65534 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 24 0x3a74e1c3a74e1c3a74e1c3a74e00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L7D256M1 : Mask (Guard 128 52) 25 7 256 65534 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 24 0x3670d9c3670d9c3670d9c3670d80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L5D128M1 : Mask (Guard 128 52) 25 5 128 8963 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 23 0xf000000f1d00000000000f1d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L9D256M1 : Mask (Guard 128 52) 25 9 256 56572 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 24 0x366c01b366c000366cd9b366c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L11D256M1 : Mask (Guard 128 52) 25 11 256 56572 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 23 0x366c01b366c000366cd9b366c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L7D128M1 : Mask (Guard 128 52) 25 7 128 64503 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 23 0x3a74e1c3c00e1c3a74e1c0078e1c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L13D256M1 : Mask (Guard 128 52) 25 13 256 1032 :=
  Bank.cover (T := guardL13D256) guardL13D256Ready 23 0x6c00000000003600000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L15D256M1 : Mask (Guard 128 52) 25 15 256 1032 :=
  Bank.cover (T := guardL15D256) guardL15D256Ready 23 0x6c00000000003600000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L5D64M1 : Mask (Guard 128 52) 25 5 64 2 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 23 0xf00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L9D128M1 : Mask (Guard 128 52) 25 9 128 65533 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 23 0x366cd9b366cd9b366cd9b366c01b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L11D128M1 : Mask (Guard 128 52) 25 11 128 65533 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 23 0x366cd9b366cd9b366cd9b366c01b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L7D64M1 : Mask (Guard 128 52) 25 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 23 0x3a74e1c3a78e1c3a74e1c3a78e1c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L9D64M1 : Mask (Guard 128 52) 25 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 22 0x3674d9c3674d9c3674d9c3674d9c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L11D64M1 : Mask (Guard 128 52) 25 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 22 0x3468d1a3468d1a3468d1a3468d1a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L7D32M1 : Mask (Guard 128 52) 25 7 32 13107 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 22 0xf1c0000e9c0000f1c0000e9c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L13D64M1 : Mask (Guard 128 52) 25 13 64 52428 :=
  Bank.cover (T := guardL13D64) guardL13D64Ready 22 0x3468000346800034680003468000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L15D64M1 : Mask (Guard 128 52) 25 15 64 52428 :=
  Bank.cover (T := guardL15D64) guardL15D64Ready 22 0x162c58b162c58b162c58b162c58b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L9D32M1 : Mask (Guard 128 52) 25 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 22 0x366cd9b366cd9b366cd9b366cd9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L11D32M1 : Mask (Guard 128 52) 25 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 22 0x183060c183060c183060c183060c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L13D32M1 : Mask (Guard 128 52) 25 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 22 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU25L15D32M1 : Mask (Guard 128 52) 25 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 22 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face25 : Face (Guard 128 52) 25 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU25L1D256M1
    (Mask.halves (l := 1) (d := 256) (m := 61404) (by decide)
    guardU25L1D512M1
    guardU25L3D512M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU25L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 2252) (by decide)
    guardU25L5D512M1
    guardU25L7D512M1) (by decide +kernel)))
    (Mask.merge (m := 65535) guardU25L3D128M1
    (Mask.halves (l := 3) (d := 128) (m := 65534) (by decide)
    guardU25L5D256M1
    guardU25L7D256M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU25L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 56572) (by decide)
    guardU25L9D256M1
    guardU25L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU25L7D128M1
    (Mask.halves (l := 7) (d := 128) (m := 1032) (by decide)
    guardU25L13D256M1
    guardU25L15D256M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU25L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 65533) (by decide)
    guardU25L9D128M1
    guardU25L11D128M1) (by decide +kernel))
    guardU25L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU25L9D64M1
    guardU25L11D64M1)
    (Mask.merge (m := 65535) guardU25L7D32M1
    (Mask.halves (l := 7) (d := 32) (m := 52428) (by decide)
    guardU25L13D64M1
    guardU25L15D64M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU25L9D32M1
    guardU25L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU25L13D32M1
    guardU25L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L1D256M1 : Mask (Guard 128 52) 26 1 256 38715 :=
  Bank.cover (T := guardL1D256) guardL1D256Ready 26 0x3e0001e007cf1e0000f9e3e00f1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L1D512M1 : Mask (Guard 128 52) 26 1 512 26820 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 26 0x70e00380000038700000070000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L3D512M1 : Mask (Guard 128 52) 26 3 512 26820 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 26 0x70e00380000038700000070000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L3D256M1 : Mask (Guard 128 52) 26 3 256 65407 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 25 0x3e7ce9d3c78e9d007ce9d3c78e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L5D512M1 : Mask (Guard 128 52) 26 5 512 128 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 25 0x38000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L7D512M1 : Mask (Guard 128 52) 26 7 512 128 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 25 0x38000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L5D256M1 : Mask (Guard 128 52) 26 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 25 0x3c74e9d3c74e9d3c74e9d3c74e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L7D256M1 : Mask (Guard 128 52) 26 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 24 0x3c78e9d3c78e9d3c78e9d3c78e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L5D128M1 : Mask (Guard 128 52) 26 5 128 64439 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 24 0x3e7cf1d3e00f1d3e00f1d007cf1d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L9D256M1 : Mask (Guard 128 52) 26 9 256 1096 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 24 0x7000000700003800000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L11D256M1 : Mask (Guard 128 52) 26 11 256 1096 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 24 0x7000000700003800000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L7D128M1 : Mask (Guard 128 52) 26 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 24 0x3c78e9d3c78e9d3c78e9d3c78e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L9D128M1 : Mask (Guard 128 52) 26 9 128 65535 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 24 0x3870e1c3870e1c3870e1c3870e1c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L11D128M1 : Mask (Guard 128 52) 26 11 128 65535 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 23 0x3870e1c3870e1c3870e1c3870e1c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L7D64M1 : Mask (Guard 128 52) 26 7 64 64503 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 23 0x3e7ce9d3e00e9d3e7ce9d007ce9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L13D128M1 : Mask (Guard 128 52) 26 13 128 1032 :=
  Bank.cover (T := guardL13D128) guardL13D128Ready 23 0x6c00000000003600000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L15D128M1 : Mask (Guard 128 52) 26 15 128 1032 :=
  Bank.cover (T := guardL15D128) guardL15D128Ready 23 0x6c00000000003600000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L9D64M1 : Mask (Guard 128 52) 26 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 23 0x3870e1c3870e1c3870e1c3870e1c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L11D64M1 : Mask (Guard 128 52) 26 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 23 0x366cd9b366cd9b366cd9b366cd9b
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L7D32M1 : Mask (Guard 128 52) 26 7 32 64511 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 23 0x3e78e9d3e00e9d3e78e9d3e7ce9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L13D64M1 : Mask (Guard 128 52) 26 13 64 1024 :=
  Bank.cover (T := guardL13D64) guardL13D64Ready 23 0x6c00000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L15D64M1 : Mask (Guard 128 52) 26 15 64 1024 :=
  Bank.cover (T := guardL15D64) guardL15D64Ready 23 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L9D32M1 : Mask (Guard 128 52) 26 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 22 0x3870e1c3870e1c3870e1c3870e1c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L11D32M1 : Mask (Guard 128 52) 26 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 22 0x183060c183060c183060c183060c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L13D32M1 : Mask (Guard 128 52) 26 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 22 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU26L15D32M1 : Mask (Guard 128 52) 26 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 22 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face26 : Face (Guard 128 52) 26 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU26L1D256M1
    (Mask.halves (l := 1) (d := 256) (m := 26820) (by decide)
    guardU26L1D512M1
    guardU26L3D512M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU26L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 128) (by decide)
    guardU26L5D512M1
    guardU26L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU26L5D256M1
    guardU26L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU26L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 1096) (by decide)
    guardU26L9D256M1
    guardU26L11D256M1) (by decide +kernel))
    guardU26L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 64) (m := 65535) (by decide)
    guardU26L9D128M1
    guardU26L11D128M1)
    (Mask.merge (m := 65535) guardU26L7D64M1
    (Mask.halves (l := 7) (d := 64) (m := 1032) (by decide)
    guardU26L13D128M1
    guardU26L15D128M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU26L9D64M1
    guardU26L11D64M1)
    (Mask.merge (m := 65535) guardU26L7D32M1
    (Mask.halves (l := 7) (d := 32) (m := 1024) (by decide)
    guardU26L13D64M1
    guardU26L15D64M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU26L9D32M1
    guardU26L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU26L13D32M1
    guardU26L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L1D512M1 : Mask (Guard 128 52) 27 1 512 65535 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 27 0x3a74e9d3a74e9d3a74e9d3a74e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L3D512M1 : Mask (Guard 128 52) 27 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 26 0x3a74e9d3a74e9d3a74e9d3a74e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L3D256M1 : Mask (Guard 128 52) 27 3 256 65535 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 26 0x3e7cf1e3e7cf1e3e7cf1e3e7cf1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L5D256M1 : Mask (Guard 128 52) 27 5 256 65407 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 25 0x407cf1e3e7cf1e007cf1e3e7cf1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L9D512M1 : Mask (Guard 128 52) 27 9 512 128 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 26 0x38000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L11D512M1 : Mask (Guard 128 52) 27 11 512 128 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 25 0x3a000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L7D256M1 : Mask (Guard 128 52) 27 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 25 0x3c78f1e3c78f1e3c78f1e3c78f1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L5D128M1 : Mask (Guard 128 52) 27 5 128 65343 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 25 0x4080f1e407cf1e0000f1e407cf1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L9D256M1 : Mask (Guard 128 52) 27 9 256 192 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 25 0x3a740000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L11D256M1 : Mask (Guard 128 52) 27 11 256 192 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 25 0x3a740000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L7D128M1 : Mask (Guard 128 52) 27 7 128 65471 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 24 0x3e80f1e407cf1e3e00f1e407cf1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L13D256M1 : Mask (Guard 128 52) 27 13 256 64 :=
  Bank.cover (T := guardL13D256) guardL13D256Ready 25 0x700000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L15D256M1 : Mask (Guard 128 52) 27 15 256 64 :=
  Bank.cover (T := guardL15D256) guardL15D256Ready 24 0x740000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L5D64M1 : Mask (Guard 128 52) 27 5 64 33 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 24 0x10000000020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L9D128M1 : Mask (Guard 128 52) 27 9 128 65502 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 24 0x3a78e9e3a78e9e3a7801e3a78e80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L11D128M1 : Mask (Guard 128 52) 27 11 128 65502 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 24 0x3a74e9d3a74e9d3a7401d3a74e80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L7D64M1 : Mask (Guard 128 52) 27 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 24 0x3e7cf1e3e7cf1e3e7cf1e3e7cf1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L9D64M1 : Mask (Guard 128 52) 27 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 24 0x3a74e9d3a74e9d3a74e9d3a74e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L11D64M1 : Mask (Guard 128 52) 27 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 23 0x3870e1c3870e1c3870e1c3870e1c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L7D32M1 : Mask (Guard 128 52) 27 7 32 31731 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 23 0x80f1f4000f1f4080f1f0000f1f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L13D64M1 : Mask (Guard 128 52) 27 13 64 33804 :=
  Bank.cover (T := guardL13D64) guardL13D64Ready 23 0x3800000007000000000003870000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L15D64M1 : Mask (Guard 128 52) 27 15 64 33804 :=
  Bank.cover (T := guardL15D64) guardL15D64Ready 23 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L9D32M1 : Mask (Guard 128 52) 27 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 23 0x3a74e9d3a74e9d3a74e9d3a74e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L11D32M1 : Mask (Guard 128 52) 27 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 23 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L13D32M1 : Mask (Guard 128 52) 27 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 23 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU27L15D32M1 : Mask (Guard 128 52) 27 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 23 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face27 : Face (Guard 128 52) 27 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    guardU27L1D512M1
    guardU27L3D512M1)
    guardU27L3D256M1)
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU27L5D256M1
    (Mask.halves (l := 5) (d := 256) (m := 128) (by decide)
    guardU27L9D512M1
    guardU27L11D512M1) (by decide +kernel))
    guardU27L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU27L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 192) (by decide)
    guardU27L9D256M1
    guardU27L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU27L7D128M1
    (Mask.halves (l := 7) (d := 128) (m := 64) (by decide)
    guardU27L13D256M1
    guardU27L15D256M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU27L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 65502) (by decide)
    guardU27L9D128M1
    guardU27L11D128M1) (by decide +kernel))
    guardU27L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU27L9D64M1
    guardU27L11D64M1)
    (Mask.merge (m := 65535) guardU27L7D32M1
    (Mask.halves (l := 7) (d := 32) (m := 33804) (by decide)
    guardU27L13D64M1
    guardU27L15D64M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU27L9D32M1
    guardU27L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU27L13D32M1
    guardU27L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
