module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 43, 44 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L1D512M2 : Mask (Guard 128 52) 43 1 512 4433 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 37 0x1830000183060c18306000030
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L1D512M3 : Mask (Guard 128 52) 43 1 512 8872 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 37 0x1830000183060c18306000030
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L1D1024M1 : Mask (Guard 128 52) 43 1 1024 52230 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 38 0x5cb80005cb8000000000000b9700
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L3D1024M1 : Mask (Guard 128 52) 43 3 1024 52230 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 37 0x5cb80005cb8000000000000b9700
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L3D512M2 : Mask (Guard 128 52) 43 3 512 21845 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 36 0x5ec17af60bd7af5ec17af60bd7af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L3D512M3 : Mask (Guard 128 52) 43 3 512 43690 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 36 0x5ec17af60bd7af5ec17af60bd7af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L3D256M2 : Mask (Guard 128 52) 43 3 256 5457 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 36 0x60017b000c182f60c17b0600182f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L3D256M3 : Mask (Guard 128 52) 43 3 256 41642 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 36 0x60017b000c182f60c17b0600182f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L5D512M1 : Mask (Guard 128 52) 43 5 512 18436 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 36 0xbc0005e00000000000000bc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L7D512M1 : Mask (Guard 128 52) 43 7 512 18436 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 36 0xb80005c00000000000000b8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L5D256M2 : Mask (Guard 128 52) 43 5 256 21841 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 35 0x60c17af00c17af60c17af60017af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L5D256M3 : Mask (Guard 128 52) 43 5 256 41642 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 35 0x60c17af00c17af60c17af60017af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L9D512M1 : Mask (Guard 128 52) 43 9 512 2052 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 36 0x5c00000000000000b8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L11D512M1 : Mask (Guard 128 52) 43 11 512 2052 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 35 0x5c00000000000000b8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L7D256M1 : Mask (Guard 128 52) 43 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 35 0x5ebd72e5ebd72e5ebd72e5ebd72e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L5D128M2 : Mask (Guard 128 52) 43 5 128 21841 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 35 0x60c17af00c17af60c17af60017af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L5D128M3 : Mask (Guard 128 52) 43 5 128 41642 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 35 0x60c17af00c17af60c17af60017af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L9D256M1 : Mask (Guard 128 52) 43 9 256 2052 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 35 0x5c00000000000000b8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L11D256M1 : Mask (Guard 128 52) 43 11 256 2052 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 35 0x5a00000000000000b4000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L7D128M1 : Mask (Guard 128 52) 43 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 35 0x5cbd72e5cbd72e5cbd72e5cbd72e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L5D64M2 : Mask (Guard 128 52) 43 5 64 5137 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 34 0x3000c180000018300001830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L5D64M3 : Mask (Guard 128 52) 43 5 64 546 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 34 0x3000c180000018300001830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L9D128M1 : Mask (Guard 128 52) 43 9 128 59852 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 34 0x5cb97005c0002e5cb80005cb8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L11D128M1 : Mask (Guard 128 52) 43 11 128 59852 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 34 0x5ab56805a0002d5ab40005ab4000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L7D64M1 : Mask (Guard 128 52) 43 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 34 0x5ebd72e5ebd72e5ebd72e5ebd72e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L9D64M1 : Mask (Guard 128 52) 43 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 34 0x5ab56ad5ab56ad5ab56ad5ab56ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L11D64M1 : Mask (Guard 128 52) 43 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 34 0x58b162c58b162c58b162c58b162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L7D32M1 : Mask (Guard 128 52) 43 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 33 0x5ebd72e5ebd72e5ebd72e5ebd72e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L9D32M1 : Mask (Guard 128 52) 43 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 33 0x58b162c58b162c58b162c58b162c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L11D32M1 : Mask (Guard 128 52) 43 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 33 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L13D32M1 : Mask (Guard 128 52) 43 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 33 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU43L15D32M1 : Mask (Guard 128 52) 43 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 33 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face43 : Face (Guard 128 52) 43 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 13305)
    guardU43L1D512M2
    guardU43L1D512M3 (by decide +kernel))
    (Mask.halves (l := 1) (d := 512) (m := 52230) (by decide)
    guardU43L1D1024M1
    guardU43L3D1024M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU43L3D512M2
    guardU43L3D512M3 (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 47099)
    guardU43L3D256M2
    guardU43L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 18436) (by decide)
    guardU43L5D512M1
    guardU43L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 63483)
    guardU43L5D256M2
    guardU43L5D256M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 2052) (by decide)
    guardU43L9D512M1
    guardU43L11D512M1) (by decide +kernel))
    guardU43L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 63483)
    guardU43L5D128M2
    guardU43L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 2052) (by decide)
    guardU43L9D256M1
    guardU43L11D256M1) (by decide +kernel))
    guardU43L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 5683)
    guardU43L5D64M2
    guardU43L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 59852) (by decide)
    guardU43L9D128M1
    guardU43L11D128M1) (by decide +kernel))
    guardU43L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU43L9D64M1
    guardU43L11D64M1)
    guardU43L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU43L9D32M1
    guardU43L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU43L13D32M1
    guardU43L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L1D512M2 : Mask (Guard 128 52) 44 1 512 4437 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 38 0x18b162018b162c58b162c58b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L1D512M3 : Mask (Guard 128 52) 44 1 512 10922 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 38 0x18b162018b162c58b162c58b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L1D1024M1 : Mask (Guard 128 52) 44 1 1024 50176 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 38 0x60c000000c000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L3D1024M1 : Mask (Guard 128 52) 44 3 1024 50176 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 38 0x5ebc00000bc00000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L3D512M1 : Mask (Guard 128 52) 44 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 37 0x60c17af60c17af60c17af60c17af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L3D256M1 : Mask (Guard 128 52) 44 3 256 13088 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 36 0x18b100018b100018800000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L5D512M1 : Mask (Guard 128 52) 44 5 512 52447 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 37 0x60bc00060bc00060bc02f60bd7af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L7D512M1 : Mask (Guard 128 52) 44 7 512 52447 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 36 0x60c000060c000060c002f60c17af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L5D256M1 : Mask (Guard 128 52) 44 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 36 0x60c57af62c17af60c57af62c17af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L7D256M1 : Mask (Guard 128 52) 44 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 36 0x60c17af60c17af60c17af60c17af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L5D128M2 : Mask (Guard 128 52) 44 5 128 5457 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 35 0x18b100c583000c58b16201830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L5D128M3 : Mask (Guard 128 52) 44 5 128 8746 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 35 0x18b100c583000c58b16201830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L9D256M1 : Mask (Guard 128 52) 44 9 256 51332 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 36 0x5ebc0005e000005e0000000bc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L11D256M1 : Mask (Guard 128 52) 44 11 256 51332 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 35 0x5ebc0005e000005e0000000bc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L7D128M1 : Mask (Guard 128 52) 44 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 35 0x60c17af60c17af60c17af60c17af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L5D64M2 : Mask (Guard 128 52) 44 5 64 5393 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 35 0x62018b100c583100018b16201831
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L5D64M3 : Mask (Guard 128 52) 44 5 64 41514 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 35 0x62018b100c583100018b16201831
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L9D128M1 : Mask (Guard 128 52) 44 9 128 18628 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 35 0xbc0005e000005ebc00000bc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L11D128M1 : Mask (Guard 128 52) 44 11 128 18628 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 35 0xb80005c000005cb800000b8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L7D64M1 : Mask (Guard 128 52) 44 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 35 0x5ebd7af5ebd7af5ebd7af5ebd7af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L9D64M1 : Mask (Guard 128 52) 44 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 34 0x5cb972e5cb972e5cb972e5cb972e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L11D64M1 : Mask (Guard 128 52) 44 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 34 0x5ab56ad5ab56ad5ab56ad5ab56ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L7D32M1 : Mask (Guard 128 52) 44 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 34 0x5ebd7af5ebd7af5ebd7af5ebd7af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L9D32M1 : Mask (Guard 128 52) 44 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 34 0x5ab56ad5ab56ad5ab56ad5ab56ad
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L11D32M1 : Mask (Guard 128 52) 44 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 34 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L13D32M1 : Mask (Guard 128 52) 44 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 33 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU44L15D32M1 : Mask (Guard 128 52) 44 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 33 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face44 : Face (Guard 128 52) 44 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 15359)
    guardU44L1D512M2
    guardU44L1D512M3 (by decide +kernel))
    (Mask.halves (l := 1) (d := 512) (m := 50176) (by decide)
    guardU44L1D1024M1
    guardU44L3D1024M1) (by decide +kernel))
    guardU44L3D512M1)
    (Mask.merge (m := 65535) guardU44L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 52447) (by decide)
    guardU44L5D512M1
    guardU44L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU44L5D256M1
    guardU44L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 14203)
    guardU44L5D128M2
    guardU44L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 51332) (by decide)
    guardU44L9D256M1
    guardU44L11D256M1) (by decide +kernel))
    guardU44L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 46907)
    guardU44L5D64M2
    guardU44L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 18628) (by decide)
    guardU44L9D128M1
    guardU44L11D128M1) (by decide +kernel))
    guardU44L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU44L9D64M1
    guardU44L11D64M1)
    guardU44L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU44L9D32M1
    guardU44L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU44L13D32M1
    guardU44L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
