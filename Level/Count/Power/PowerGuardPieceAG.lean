module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 45, 46 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L1D512M1 : Mask (Guard 128 52) 45 1 512 768 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 38 0x193200000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L1D1024M1 : Mask (Guard 128 52) 45 1 1024 64767 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 39 0x60c183060c000060c183060c1830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L3D1024M1 : Mask (Guard 128 52) 45 3 1024 64767 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 38 0x60c183060c000060c183060c1830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L3D512M1 : Mask (Guard 128 52) 45 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 38 0x62c583062c583062c583062c5830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L3D256M2 : Mask (Guard 128 52) 45 3 256 4432 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 37 0x1932000193264c99326400000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L3D256M3 : Mask (Guard 128 52) 45 3 256 8872 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 37 0x1932000193264c99326400000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L5D512M1 : Mask (Guard 128 52) 45 5 512 52231 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 37 0x62c400062c4000000000000c5830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L7D512M1 : Mask (Guard 128 52) 45 7 512 52231 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 37 0x62c400062c4000000000000c5830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L5D256M1 : Mask (Guard 128 52) 45 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 37 0x62c583062c583062c583062c5830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L7D256M1 : Mask (Guard 128 52) 45 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 36 0x62c583062c583062c583062c5830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L5D128M2 : Mask (Guard 128 52) 45 5 128 5457 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 36 0x64018b100c98b164c98b164018b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L5D128M3 : Mask (Guard 128 52) 45 5 128 41642 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 36 0x64018b100c98b164c98b164018b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L9D256M1 : Mask (Guard 128 52) 45 9 256 18436 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 36 0xc40006000000000000000c4000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L11D256M1 : Mask (Guard 128 52) 45 11 256 18436 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 36 0xc00006000000000000000c0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L7D128M1 : Mask (Guard 128 52) 45 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 36 0x62c583062c583062c583062c5830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L5D64M1 : Mask (Guard 128 52) 45 5 64 4897 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 35 0x32000193200019000000032
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L9D128M1 : Mask (Guard 128 52) 45 9 128 60638 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 36 0x5ebd7805ebc0005ebc02f5ebd780
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L11D128M1 : Mask (Guard 128 52) 45 11 128 60638 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 35 0x5ebd7805ebc0005ebc02f5ebd780
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L7D64M1 : Mask (Guard 128 52) 45 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 35 0x62c583062c583062c583062c5830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L9D64M1 : Mask (Guard 128 52) 45 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 35 0x5ebd7af5ebd7af5ebd7af5ebd7af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L11D64M1 : Mask (Guard 128 52) 45 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 35 0x5cb972e5cb972e5cb972e5cb972e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L7D32M1 : Mask (Guard 128 52) 45 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 35 0x60c183060c183060c183060c1830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L9D32M1 : Mask (Guard 128 52) 45 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 34 0x5cb972e5cb972e5cb972e5cb972e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L11D32M1 : Mask (Guard 128 52) 45 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 34 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L13D32M1 : Mask (Guard 128 52) 45 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 34 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU45L15D32M1 : Mask (Guard 128 52) 45 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 34 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face45 : Face (Guard 128 52) 45 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU45L1D512M1
    (Mask.halves (l := 1) (d := 512) (m := 64767) (by decide)
    guardU45L1D1024M1
    guardU45L3D1024M1) (by decide +kernel))
    guardU45L3D512M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 13304)
    guardU45L3D256M2
    guardU45L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 52231) (by decide)
    guardU45L5D512M1
    guardU45L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU45L5D256M1
    guardU45L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 47099)
    guardU45L5D128M2
    guardU45L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 18436) (by decide)
    guardU45L9D256M1
    guardU45L11D256M1) (by decide +kernel))
    guardU45L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU45L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 60638) (by decide)
    guardU45L9D128M1
    guardU45L11D128M1) (by decide +kernel))
    guardU45L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU45L9D64M1
    guardU45L11D64M1)
    guardU45L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU45L9D32M1
    guardU45L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU45L13D32M1
    guardU45L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L1D512M2 : Mask (Guard 128 52) 46 1 512 276 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 39 0x198000019b3660003300cc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L1D512M3 : Mask (Guard 128 52) 46 1 512 8832 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 39 0x198000019b3660003300cc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L1D1024M1 : Mask (Guard 128 52) 46 1 1024 56427 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 40 0x62c403162c400000c588062018b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L3D1024M1 : Mask (Guard 128 52) 46 3 1024 56427 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 39 0x62c403162c400000c588062018b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L3D512M2 : Mask (Guard 128 52) 46 3 512 21845 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 38 0x66cd93266cd93266cd93266cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L3D512M3 : Mask (Guard 128 52) 46 3 512 43690 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 38 0x66cd93266cd93266cd93266cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L3D256M2 : Mask (Guard 128 52) 46 3 256 4436 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 38 0x19b200019b366cd9b266cd980
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L3D256M3 : Mask (Guard 128 52) 46 3 256 8874 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 38 0x19b200019b366cd9b266cd980
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L5D512M1 : Mask (Guard 128 52) 46 5 512 52225 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 38 0x64c800064c800000000000000031
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L7D512M1 : Mask (Guard 128 52) 46 7 512 52225 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 38 0x62c400062c400000000000000031
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L5D256M2 : Mask (Guard 128 52) 46 5 256 5461 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 37 0x193266cd93266cd93266cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L5D256M3 : Mask (Guard 128 52) 46 5 256 10922 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 37 0x193266cd93266cd93266cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L9D512M1 : Mask (Guard 128 52) 46 9 512 49152 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 38 0x62c4000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L11D512M1 : Mask (Guard 128 52) 46 11 512 49152 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 37 0x62c4000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L7D256M1 : Mask (Guard 128 52) 46 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 37 0x64c98b164c98b164c98b164c98b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L5D128M2 : Mask (Guard 128 52) 46 5 128 5461 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 37 0x193200cd93266cd93266cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L5D128M3 : Mask (Guard 128 52) 46 5 128 8874 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 37 0x193200cd93266cd93266cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L9D256M1 : Mask (Guard 128 52) 46 9 256 51200 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 37 0x62c4000620000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L11D256M1 : Mask (Guard 128 52) 46 11 256 51200 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 37 0x60c4000600000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L7D128M1 : Mask (Guard 128 52) 46 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 36 0x64c98b164c98b164c98b164c98b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L5D64M2 : Mask (Guard 128 52) 46 5 64 4417 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 36 0x19b300019b300cd9806600033
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L5D64M3 : Mask (Guard 128 52) 46 5 64 8744 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 36 0x19b300019b300cd9806600033
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L9D128M1 : Mask (Guard 128 52) 46 9 128 52374 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 36 0x62c400062c4000620003100c5880
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L11D128M1 : Mask (Guard 128 52) 46 11 128 52374 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 36 0x60c000060c0000600003000c1800
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L7D64M1 : Mask (Guard 128 52) 46 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 36 0x64c98b164c98b164c98b164c98b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L9D64M1 : Mask (Guard 128 52) 46 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 36 0x60c183060c183060c183060c1830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L11D64M1 : Mask (Guard 128 52) 46 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 35 0x5ebd7af5ebd7af5ebd7af5ebd7af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L7D32M1 : Mask (Guard 128 52) 46 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 35 0x64c98b164c98b164c98b164c98b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L9D32M1 : Mask (Guard 128 52) 46 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 35 0x5ebd7af5ebd7af5ebd7af5ebd7af
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L11D32M1 : Mask (Guard 128 52) 46 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 35 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L13D32M1 : Mask (Guard 128 52) 46 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 35 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU46L15D32M1 : Mask (Guard 128 52) 46 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 35 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face46 : Face (Guard 128 52) 46 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 9108)
    guardU46L1D512M2
    guardU46L1D512M3 (by decide +kernel))
    (Mask.halves (l := 1) (d := 512) (m := 56427) (by decide)
    guardU46L1D1024M1
    guardU46L3D1024M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU46L3D512M2
    guardU46L3D512M3 (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 13310)
    guardU46L3D256M2
    guardU46L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 52225) (by decide)
    guardU46L5D512M1
    guardU46L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 16383)
    guardU46L5D256M2
    guardU46L5D256M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 49152) (by decide)
    guardU46L9D512M1
    guardU46L11D512M1) (by decide +kernel))
    guardU46L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 14335)
    guardU46L5D128M2
    guardU46L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 51200) (by decide)
    guardU46L9D256M1
    guardU46L11D256M1) (by decide +kernel))
    guardU46L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 13161)
    guardU46L5D64M2
    guardU46L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 52374) (by decide)
    guardU46L9D128M1
    guardU46L11D128M1) (by decide +kernel))
    guardU46L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU46L9D64M1
    guardU46L11D64M1)
    guardU46L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU46L9D32M1
    guardU46L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU46L13D32M1
    guardU46L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
