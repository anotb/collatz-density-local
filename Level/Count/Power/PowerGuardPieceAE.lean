module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 40, 41, 42 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L1D512M2 : Mask (Guard 128 52) 40 1 512 5457 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 35 0x5a016ad00b562c5ab56ad5a0162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L1D512M3 : Mask (Guard 128 52) 40 1 512 41642 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 35 0x5a016ad00b562c5ab56ad5a0162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L1D1024M1 : Mask (Guard 128 52) 40 1 1024 18436 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 36 0xac0005600000000000000ac000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L3D1024M1 : Mask (Guard 128 52) 40 3 1024 18436 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 35 0xac0005600000000000000ac000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L3D512M1 : Mask (Guard 128 52) 40 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 35 0x56ad5ab56ad5ab56ad5ab56ad5ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L3D256M2 : Mask (Guard 128 52) 40 3 256 21777 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 34 0x5ab562c5ab562c000162c5a0162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L3D256M3 : Mask (Guard 128 52) 40 3 256 43562 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 34 0x5ab562c5ab562c000162c5a0162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L5D512M1 : Mask (Guard 128 52) 40 5 512 196 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 34 0x56b000000b0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L7D512M1 : Mask (Guard 128 52) 40 7 512 196 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 34 0x56ac00000ac000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L5D256M1 : Mask (Guard 128 52) 40 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 34 0x58b15ab58b15ab58b15ab58b15ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L7D256M1 : Mask (Guard 128 52) 40 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 33 0x58b15ab58b15ab58b15ab58b15ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L5D128M2 : Mask (Guard 128 52) 40 5 128 21781 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 33 0x5ab55ac5ab55ac00015ac5ab55ac
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L5D128M3 : Mask (Guard 128 52) 40 5 128 43562 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 33 0x5ab55ac5ab55ac00015ac5ab55ac
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L9D256M1 : Mask (Guard 128 52) 40 9 256 192 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 33 0x56ac0000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L11D256M1 : Mask (Guard 128 52) 40 11 256 192 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 33 0x54a80000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L7D128M1 : Mask (Guard 128 52) 40 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 33 0x56ad5ab56ad5ab56ad5ab56ad5ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L5D64M1 : Mask (Guard 128 52) 40 5 64 8499 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 32 0x1680000002d00016ad00016ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L9D128M1 : Mask (Guard 128 52) 40 9 128 57036 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 32 0x56ac02b56ad58056ac00056ac000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L11D128M1 : Mask (Guard 128 52) 40 11 128 57036 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 32 0x54a802a54a950054a800054a8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L7D64M1 : Mask (Guard 128 52) 40 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 32 0x58b15ab58b15ab58b15ab58b15ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L9D64M1 : Mask (Guard 128 52) 40 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 32 0x52a54a952a54a952a54a952a54a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L11D64M1 : Mask (Guard 128 52) 40 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 32 0x52a54a952a54a952a54a952a54a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L7D32M1 : Mask (Guard 128 52) 40 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 31 0x58b15ab58b15ab58b15ab58b15ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L9D32M1 : Mask (Guard 128 52) 40 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 31 0x52a54a952a54a952a54a952a54a9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L11D32M1 : Mask (Guard 128 52) 40 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 31 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L13D32M1 : Mask (Guard 128 52) 40 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 31 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU40L15D32M1 : Mask (Guard 128 52) 40 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 31 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face40 : Face (Guard 128 52) 40 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 47099)
    guardU40L1D512M2
    guardU40L1D512M3 (by decide +kernel))
    (Mask.halves (l := 1) (d := 512) (m := 18436) (by decide)
    guardU40L1D1024M1
    guardU40L3D1024M1) (by decide +kernel))
    guardU40L3D512M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 65339)
    guardU40L3D256M2
    guardU40L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 196) (by decide)
    guardU40L5D512M1
    guardU40L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU40L5D256M1
    guardU40L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 65343)
    guardU40L5D128M2
    guardU40L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 192) (by decide)
    guardU40L9D256M1
    guardU40L11D256M1) (by decide +kernel))
    guardU40L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU40L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 57036) (by decide)
    guardU40L9D128M1
    guardU40L11D128M1) (by decide +kernel))
    guardU40L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU40L9D64M1
    guardU40L11D64M1)
    guardU40L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU40L9D32M1
    guardU40L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU40L13D32M1
    guardU40L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L1D512M2 : Mask (Guard 128 52) 41 1 512 21845 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 36 0x5cb96ad00b96ad5cb96ad5cb96ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L1D512M3 : Mask (Guard 128 52) 41 1 512 41642 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 36 0x5cb96ad00b96ad5cb96ad5cb96ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L1D1024M1 : Mask (Guard 128 52) 41 1 1024 2048 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 36 0x580000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L3D1024M1 : Mask (Guard 128 52) 41 3 1024 2048 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 36 0x580000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L3D512M1 : Mask (Guard 128 52) 41 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 35 0x5ab562c5ab562c5ab562c5ab562c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L3D256M2 : Mask (Guard 128 52) 41 3 256 21841 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 35 0x5cb96ad00b96ad00b96ad5c016ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L3D256M3 : Mask (Guard 128 52) 41 3 256 41514 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 35 0x5cb96ad00b96ad00b96ad5c016ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L5D512M1 : Mask (Guard 128 52) 41 5 512 2180 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 35 0x5800000580000000b0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L7D512M1 : Mask (Guard 128 52) 41 7 512 2180 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 35 0x5800000580000000b0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L5D256M1 : Mask (Guard 128 52) 41 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 34 0x5ab562c5ab962c5ab562c5ab962c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L7D256M1 : Mask (Guard 128 52) 41 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 34 0x5ab562c5ab562c5ab562c5ab562c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L5D128M2 : Mask (Guard 128 52) 41 5 128 21845 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 34 0x5cb962c5cb962c5cb962c5cb962c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L5D128M3 : Mask (Guard 128 52) 41 5 128 43690 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 34 0x5cb962c5cb962c5cb962c5cb962c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L7D128M1 : Mask (Guard 128 52) 41 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 33 0x5ab562c5ab562c5ab562c5ab562c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L5D64M2 : Mask (Guard 128 52) 41 5 64 21777 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 33 0x5cb96ad00b972e00016ad000172e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L5D64M3 : Mask (Guard 128 52) 41 5 64 41506 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 33 0x5cb96ad00b972e00016ad000172e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L9D128M1 : Mask (Guard 128 52) 41 9 128 2252 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 33 0x560000056ac00056ac000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L11D128M1 : Mask (Guard 128 52) 41 11 128 2252 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 33 0x560000056ac00056ac000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L7D64M1 : Mask (Guard 128 52) 41 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 33 0x58b162c58b162c58b162c58b162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L9D64M1 : Mask (Guard 128 52) 41 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 32 0x56ad5ab56ad5ab56ad5ab56ad5ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L11D64M1 : Mask (Guard 128 52) 41 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 32 0x54a952a54a952a54a952a54a952a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L7D32M1 : Mask (Guard 128 52) 41 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 32 0x58b162c58b162c58b162c58b162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L9D32M1 : Mask (Guard 128 52) 41 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 32 0x54a952a54a952a54a952a54a952a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L11D32M1 : Mask (Guard 128 52) 41 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 32 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L13D32M1 : Mask (Guard 128 52) 41 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 32 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU41L15D32M1 : Mask (Guard 128 52) 41 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 31 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face41 : Face (Guard 128 52) 41 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 63487)
    guardU41L1D512M2
    guardU41L1D512M3 (by decide +kernel))
    (Mask.halves (l := 1) (d := 512) (m := 2048) (by decide)
    guardU41L1D1024M1
    guardU41L3D1024M1) (by decide +kernel))
    guardU41L3D512M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 63355)
    guardU41L3D256M2
    guardU41L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 2180) (by decide)
    guardU41L5D512M1
    guardU41L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU41L5D256M1
    guardU41L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    guardU41L5D128M2
    guardU41L5D128M3 (by decide +kernel))
    guardU41L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 63283)
    guardU41L5D64M2
    guardU41L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 2252) (by decide)
    guardU41L9D128M1
    guardU41L11D128M1) (by decide +kernel))
    guardU41L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU41L9D64M1
    guardU41L11D64M1)
    guardU41L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU41L9D32M1
    guardU41L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU41L13D32M1
    guardU41L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L1D512M2 : Mask (Guard 128 52) 42 1 512 5440 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 36 0x17af00bd7af00bd7805e00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L1D512M3 : Mask (Guard 128 52) 42 1 512 8744 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 36 0x17af00bd7af00bd7805e00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L1D1024M1 : Mask (Guard 128 52) 42 1 1024 51351 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 37 0x5ab40005a000005a0002d00b56ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L3D1024M1 : Mask (Guard 128 52) 42 3 1024 51351 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 36 0x5ab40005a000005a0002d00b56ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L3D512M1 : Mask (Guard 128 52) 42 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 36 0x5cb96ad5cb96ad5cb96ad5cb96ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L3D256M2 : Mask (Guard 128 52) 42 3 256 5441 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 35 0x5e0002f00bd72e00bd7805e0172e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L3D256M3 : Mask (Guard 128 52) 42 3 256 33322 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 35 0x5e0002f00bd72e00bd7805e0172e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L5D512M1 : Mask (Guard 128 52) 42 5 512 26772 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 35 0xb96805c000005c0002d00b8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L7D512M1 : Mask (Guard 128 52) 42 7 512 26772 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 35 0xb56805a000005a0002d00b4000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L5D256M1 : Mask (Guard 128 52) 42 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 35 0x5cb96ad5cb96ad5cb96ad5cb96ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L7D256M1 : Mask (Guard 128 52) 42 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 35 0x5ab56ad5ab56ad5ab56ad5ab56ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L5D128M2 : Mask (Guard 128 52) 42 5 128 21841 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 34 0x5ebd72e5ebd72e00bd72e5e0172e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L5D128M3 : Mask (Guard 128 52) 42 5 128 43562 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 34 0x5ebd72e5ebd72e00bd72e5e0172e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L9D256M1 : Mask (Guard 128 52) 42 9 256 132 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 34 0x5a0000000b4000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L11D256M1 : Mask (Guard 128 52) 42 11 256 132 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 34 0x580000000b4000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L7D128M1 : Mask (Guard 128 52) 42 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 34 0x5cb96ad5cb96ad5cb96ad5cb96ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L5D64M2 : Mask (Guard 128 52) 42 5 64 21777 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 34 0x5ebd72e00bd72e000172e5e0172e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L5D64M3 : Mask (Guard 128 52) 42 5 64 41514 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 34 0x5ebd72e00bd72e000172e5e0172e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L9D128M1 : Mask (Guard 128 52) 42 9 128 2244 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 34 0x580000058b000000b0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L11D128M1 : Mask (Guard 128 52) 42 11 128 2244 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 34 0x580000058b000000b0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L7D64M1 : Mask (Guard 128 52) 42 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 33 0x5cb96ad5cb96ad5cb96ad5cb96ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L9D64M1 : Mask (Guard 128 52) 42 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 33 0x58b162c58b162c58b162c58b162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L11D64M1 : Mask (Guard 128 52) 42 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 33 0x56ad5ab56ad5ab56ad5ab56ad5ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L7D32M1 : Mask (Guard 128 52) 42 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 33 0x5ab56ad5ab56ad5ab56ad5ab56ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L9D32M1 : Mask (Guard 128 52) 42 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 32 0x56ad5ab56ad5ab56ad5ab56ad5ab
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L11D32M1 : Mask (Guard 128 52) 42 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 32 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L13D32M1 : Mask (Guard 128 52) 42 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 32 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU42L15D32M1 : Mask (Guard 128 52) 42 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 32 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face42 : Face (Guard 128 52) 42 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 14184)
    guardU42L1D512M2
    guardU42L1D512M3 (by decide +kernel))
    (Mask.halves (l := 1) (d := 512) (m := 51351) (by decide)
    guardU42L1D1024M1
    guardU42L3D1024M1) (by decide +kernel))
    guardU42L3D512M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 38763)
    guardU42L3D256M2
    guardU42L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 26772) (by decide)
    guardU42L5D512M1
    guardU42L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU42L5D256M1
    guardU42L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 65403)
    guardU42L5D128M2
    guardU42L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 132) (by decide)
    guardU42L9D256M1
    guardU42L11D256M1) (by decide +kernel))
    guardU42L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 63291)
    guardU42L5D64M2
    guardU42L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 2244) (by decide)
    guardU42L9D128M1
    guardU42L11D128M1) (by decide +kernel))
    guardU42L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU42L9D64M1
    guardU42L11D64M1)
    guardU42L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU42L9D32M1
    guardU42L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU42L13D32M1
    guardU42L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
