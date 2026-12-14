module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 59 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L1D1024M2 : Mask (Guard 128 52) 59 1 1024 4352 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 48 0x2040000204080020000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L1D1024M3 : Mask (Guard 128 52) 59 1 1024 8864 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 48 0x2040000204080020000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L1D2048M4 : Mask (Guard 128 52) 59 1 2048 17 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 48 0x8100000810000001000408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L1D2048M5 : Mask (Guard 128 52) 59 1 2048 17476 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 48 0x8100000810000001000408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L1D2048M3 : Mask (Guard 128 52) 59 1 2048 34826 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 48 0x8100000810000001000408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D2048M2 : Mask (Guard 128 52) 59 3 2048 17493 :=
  Bank.cover (T := guardL3D2048) guardL3D2048Ready 48 0x7efc0007efc00000fc03f7efdfbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D2048M3 : Mask (Guard 128 52) 59 3 2048 34826 :=
  Bank.cover (T := guardL3D2048) guardL3D2048Ready 48 0x7efc0007efc00000fc03f7efdfbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D1024M4 : Mask (Guard 128 52) 59 3 1024 4369 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 47 0x8102040810204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D1024M5 : Mask (Guard 128 52) 59 3 1024 17476 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 47 0x8102040810204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D1024M6 : Mask (Guard 128 52) 59 3 1024 8738 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 47 0x8102040810204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D1024M7 : Mask (Guard 128 52) 59 3 1024 34952 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 47 0x8102040810204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D512M4 : Mask (Guard 128 52) 59 3 512 4369 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 47 0x2040000204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D512M5 : Mask (Guard 128 52) 59 3 512 68 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 47 0x2040000204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D512M6 : Mask (Guard 128 52) 59 3 512 8738 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 47 0x2040000204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L3D512M7 : Mask (Guard 128 52) 59 3 512 136 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 47 0x2040000204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D1024M2 : Mask (Guard 128 52) 59 5 1024 17408 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 47 0x8100000810000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D1024M3 : Mask (Guard 128 52) 59 5 1024 34816 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 47 0x8100000810000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D1024M1 : Mask (Guard 128 52) 59 7 1024 52224 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 47 0x7efc0007efc00000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D512M4 : Mask (Guard 128 52) 59 5 512 4369 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 46 0x2040010204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D512M5 : Mask (Guard 128 52) 59 5 512 1092 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 46 0x2040010204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D512M6 : Mask (Guard 128 52) 59 5 512 8738 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 46 0x2040010204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D512M7 : Mask (Guard 128 52) 59 5 512 136 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 46 0x2040010204081020408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L9D1024M1 : Mask (Guard 128 52) 59 9 1024 51200 :=
  Bank.cover (T := guardL9D1024) guardL9D1024Ready 46 0x8100000800000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L11D1024M1 : Mask (Guard 128 52) 59 11 1024 51200 :=
  Bank.cover (T := guardL11D1024) guardL11D1024Ready 46 0x7efc0007e0000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D512M4 : Mask (Guard 128 52) 59 7 512 4369 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 46 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D512M5 : Mask (Guard 128 52) 59 7 512 17476 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 46 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D512M6 : Mask (Guard 128 52) 59 7 512 8738 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 46 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D512M7 : Mask (Guard 128 52) 59 7 512 34952 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 46 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D256M4 : Mask (Guard 128 52) 59 5 256 4369 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 46 0x2040010204081020408002040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D256M5 : Mask (Guard 128 52) 59 5 256 1088 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 46 0x2040010204081020408002040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D256M6 : Mask (Guard 128 52) 59 5 256 8738 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 46 0x2040010204081020408002040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D256M7 : Mask (Guard 128 52) 59 5 256 136 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 46 0x2040010204081020408002040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L9D512M1 : Mask (Guard 128 52) 59 9 512 51204 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 46 0x7efc0007e00000000000000fc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L11D512M1 : Mask (Guard 128 52) 59 11 512 51204 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 46 0x7efc0007e00000000000000fc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D256M2 : Mask (Guard 128 52) 59 7 256 5461 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 45 0x8001fbf0101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D256M3 : Mask (Guard 128 52) 59 7 256 41642 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 45 0x8001fbf0101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L13D512M1 : Mask (Guard 128 52) 59 13 512 18432 :=
  Bank.cover (T := guardL13D512) guardL13D512Ready 45 0xfc0007e0000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L15D512M1 : Mask (Guard 128 52) 59 15 512 18432 :=
  Bank.cover (T := guardL15D512) guardL15D512Ready 45 0xfc0007e0000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D128M2 : Mask (Guard 128 52) 59 5 128 4353 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 45 0x40000204000020000000040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L5D128M3 : Mask (Guard 128 52) 59 5 128 544 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 45 0x40000204000020000000040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L9D256M2 : Mask (Guard 128 52) 59 9 256 17492 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 45 0x8101f8080fc000810003f80fdf80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L9D256M6 : Mask (Guard 128 52) 59 9 256 8194 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 45 0x8101f8080fc000810003f80fdf80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L9D256M7 : Mask (Guard 128 52) 59 9 256 34952 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 45 0x8101f8080fc000810003f80fdf80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L11D256M1 : Mask (Guard 128 52) 59 11 256 60638 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 45 0x7efdf007efc0007efc03e7efdf00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D128M4 : Mask (Guard 128 52) 59 7 128 4369 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 45 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D128M5 : Mask (Guard 128 52) 59 7 128 17476 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 45 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D128M6 : Mask (Guard 128 52) 59 7 128 8738 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 45 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D128M7 : Mask (Guard 128 52) 59 7 128 34952 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 45 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L9D128M1 : Mask (Guard 128 52) 59 9 128 65535 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 44 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L11D128M1 : Mask (Guard 128 52) 59 11 128 65535 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 44 0x7cf9f3e7cf9f3e7cf9f3e7cf9f3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D64M4 : Mask (Guard 128 52) 59 7 64 4369 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 44 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D64M5 : Mask (Guard 128 52) 59 7 64 17476 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 44 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D64M6 : Mask (Guard 128 52) 59 7 64 8738 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 44 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D64M7 : Mask (Guard 128 52) 59 7 64 34952 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 44 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L9D64M1 : Mask (Guard 128 52) 59 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 44 0x7cf9f3e7cf9f3e7cf9f3e7cf9f3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L11D64M1 : Mask (Guard 128 52) 59 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 44 0x7af5ebd7af5ebd7af5ebd7af5ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D32M4 : Mask (Guard 128 52) 59 7 32 4369 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 43 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D32M5 : Mask (Guard 128 52) 59 7 32 17476 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 43 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D32M6 : Mask (Guard 128 52) 59 7 32 8738 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 43 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L7D32M7 : Mask (Guard 128 52) 59 7 32 34952 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 43 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L9D32M1 : Mask (Guard 128 52) 59 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 43 0x7af5ebd7af5ebd7af5ebd7af5ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L11D32M1 : Mask (Guard 128 52) 59 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 43 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L13D32M1 : Mask (Guard 128 52) 59 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 43 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU59L15D32M1 : Mask (Guard 128 52) 59 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 43 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face59 : Face (Guard 128 52) 59 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 512) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 13216)
    guardU59L1D1024M2
    guardU59L1D1024M3 (by decide +kernel))
    (Mask.halves (l := 1) (d := 1024) (m := 52319) (by decide)
    (Mask.merge (m := 52319)
    (Mask.merge (m := 17493)
    guardU59L1D2048M4
    guardU59L1D2048M5 (by decide +kernel))
    guardU59L1D2048M3 (by decide +kernel))
    (Mask.merge (m := 52319)
    guardU59L3D2048M2
    guardU59L3D2048M3 (by decide +kernel))) (by decide +kernel))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU59L3D1024M4
    guardU59L3D1024M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU59L3D1024M6
    guardU59L3D1024M7 (by decide +kernel)) (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 13311)
    (Mask.merge (m := 4437)
    guardU59L3D512M4
    guardU59L3D512M5 (by decide +kernel))
    (Mask.merge (m := 8874)
    guardU59L3D512M6
    guardU59L3D512M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 3) (d := 512) (m := 52224) (by decide)
    (Mask.merge (m := 52224)
    guardU59L5D1024M2
    guardU59L5D1024M3 (by decide +kernel))
    guardU59L7D1024M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 14335)
    (Mask.merge (m := 5461)
    guardU59L5D512M4
    guardU59L5D512M5 (by decide +kernel))
    (Mask.merge (m := 8874)
    guardU59L5D512M6
    guardU59L5D512M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 5) (d := 512) (m := 51200) (by decide)
    guardU59L9D1024M1
    guardU59L11D1024M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU59L7D512M4
    guardU59L7D512M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU59L7D512M6
    guardU59L7D512M7 (by decide +kernel)) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 14331)
    (Mask.merge (m := 5457)
    guardU59L5D256M4
    guardU59L5D256M5 (by decide +kernel))
    (Mask.merge (m := 8874)
    guardU59L5D256M6
    guardU59L5D256M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 51204) (by decide)
    guardU59L9D512M1
    guardU59L11D512M1) (by decide +kernel))
    (Mask.merge (m := 65535) (Mask.merge (m := 47103)
    guardU59L7D256M2
    guardU59L7D256M3 (by decide +kernel))
    (Mask.halves (l := 7) (d := 256) (m := 18432) (by decide)
    guardU59L13D512M1
    guardU59L15D512M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 4897)
    guardU59L5D128M2
    guardU59L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 60638) (by decide)
    (Mask.merge (m := 60638)
    guardU59L9D256M2
    (Mask.merge (m := 43146)
    guardU59L9D256M6
    guardU59L9D256M7 (by decide +kernel)) (by decide +kernel))
    guardU59L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU59L7D128M4
    guardU59L7D128M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU59L7D128M6
    guardU59L7D128M7 (by decide +kernel)) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 64) (m := 65535) (by decide)
    guardU59L9D128M1
    guardU59L11D128M1)
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU59L7D64M4
    guardU59L7D64M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU59L7D64M6
    guardU59L7D64M7 (by decide +kernel)) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU59L9D64M1
    guardU59L11D64M1)
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU59L7D32M4
    guardU59L7D32M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU59L7D32M6
    guardU59L7D32M7 (by decide +kernel)) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU59L9D32M1
    guardU59L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU59L13D32M1
    guardU59L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
