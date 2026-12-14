module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 58 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L1D1024M1 : Mask (Guard 128 52) 58 1 1024 4864 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 47 0x3f0001fbf00000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L1D2048M2 : Mask (Guard 128 52) 58 1 2048 17493 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 48 0x7cf9f007cf80007cf9f3e7cf9f3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L1D2048M3 : Mask (Guard 128 52) 58 1 2048 43178 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 48 0x7cf9f007cf80007cf9f3e7cf9f3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D2048M2 : Mask (Guard 128 52) 58 3 2048 17493 :=
  Bank.cover (T := guardL3D2048) guardL3D2048Ready 47 0x7cf9f007cf80007cf9f3e7cf9f3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D2048M3 : Mask (Guard 128 52) 58 3 2048 43178 :=
  Bank.cover (T := guardL3D2048) guardL3D2048Ready 47 0x7cf9f007cf80007cf9f3e7cf9f3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D1024M4 : Mask (Guard 128 52) 58 3 1024 4369 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 47 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D1024M5 : Mask (Guard 128 52) 58 3 1024 17476 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 47 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D1024M6 : Mask (Guard 128 52) 58 3 1024 8738 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 47 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D1024M7 : Mask (Guard 128 52) 58 3 1024 34952 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 47 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D512M4 : Mask (Guard 128 52) 58 3 512 4369 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 46 0x1fbf0001fbf7efdfbf7e0003f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D512M5 : Mask (Guard 128 52) 58 3 512 64 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 46 0x1fbf0001fbf7efdfbf7e0003f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D512M6 : Mask (Guard 128 52) 58 3 512 8736 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 46 0x1fbf0001fbf7efdfbf7e0003f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L3D512M7 : Mask (Guard 128 52) 58 3 512 136 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 46 0x1fbf0001fbf7efdfbf7e0003f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D1024M2 : Mask (Guard 128 52) 58 5 1024 17412 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 46 0x7efc0007efc000000000000fdf00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D1024M3 : Mask (Guard 128 52) 58 5 1024 34818 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 46 0x7efc0007efc000000000000fdf00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D1024M1 : Mask (Guard 128 52) 58 7 1024 52230 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 46 0x7cf80007cf8000000000000f9f00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D512M4 : Mask (Guard 128 52) 58 5 512 4369 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 46 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D512M5 : Mask (Guard 128 52) 58 5 512 17476 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 46 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D512M6 : Mask (Guard 128 52) 58 5 512 8738 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 46 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D512M7 : Mask (Guard 128 52) 58 5 512 34952 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 46 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D512M4 : Mask (Guard 128 52) 58 7 512 4369 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 45 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D512M5 : Mask (Guard 128 52) 58 7 512 17476 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 45 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D512M6 : Mask (Guard 128 52) 58 7 512 8738 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 45 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D512M7 : Mask (Guard 128 52) 58 7 512 34952 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 45 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D256M4 : Mask (Guard 128 52) 58 5 256 4369 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 45 0x1fbf00fdfbf7efdfbf7e01fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D256M5 : Mask (Guard 128 52) 58 5 256 1088 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 45 0x1fbf00fdfbf7efdfbf7e01fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D256M6 : Mask (Guard 128 52) 58 5 256 8738 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 45 0x1fbf00fdfbf7efdfbf7e01fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D256M7 : Mask (Guard 128 52) 58 5 256 136 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 45 0x1fbf00fdfbf7efdfbf7e01fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L9D512M1 : Mask (Guard 128 52) 58 9 512 51204 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 45 0x7cfc0007e00000000000000f8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L11D512M1 : Mask (Guard 128 52) 58 11 512 51204 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 45 0x7cf80007c00000000000000f8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D256M4 : Mask (Guard 128 52) 58 7 256 4369 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 45 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D256M5 : Mask (Guard 128 52) 58 7 256 17476 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 45 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D256M6 : Mask (Guard 128 52) 58 7 256 8738 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 45 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D256M7 : Mask (Guard 128 52) 58 7 256 34952 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 45 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D128M1 : Mask (Guard 128 52) 58 5 128 4129 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 44 0x3f00000000001f80000003f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L9D256M4 : Mask (Guard 128 52) 58 9 256 272 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 44 0x7efdf007efdf3e7efc03e7efdf00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L9D256M5 : Mask (Guard 128 52) 58 9 256 17476 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 44 0x7efdf007efdf3e7efc03e7efdf00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L9D256M6 : Mask (Guard 128 52) 58 9 256 8706 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 44 0x7efdf007efdf3e7efc03e7efdf00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L9D256M7 : Mask (Guard 128 52) 58 9 256 34952 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 44 0x7efdf007efdf3e7efc03e7efdf00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L11D256M1 : Mask (Guard 128 52) 58 11 256 61406 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 44 0x7cf9e807cf9ebd7cf803d7cf9e80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D128M4 : Mask (Guard 128 52) 58 7 128 4369 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 44 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D128M5 : Mask (Guard 128 52) 58 7 128 17476 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 44 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D128M6 : Mask (Guard 128 52) 58 7 128 8738 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 44 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D128M7 : Mask (Guard 128 52) 58 7 128 34952 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 44 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L5D64M1 : Mask (Guard 128 52) 58 5 64 33 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 44 0x1f80000003f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L9D128M1 : Mask (Guard 128 52) 58 9 128 65502 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 44 0x7cf9ebd7cf9ebd7cf803d7cf9e80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L11D128M1 : Mask (Guard 128 52) 58 11 128 65502 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 44 0x7af5ebd7af5ebd7af403d7af5e80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D64M4 : Mask (Guard 128 52) 58 7 64 4369 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 43 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D64M5 : Mask (Guard 128 52) 58 7 64 17476 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 43 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D64M6 : Mask (Guard 128 52) 58 7 64 8738 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 43 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D64M7 : Mask (Guard 128 52) 58 7 64 34952 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 43 0x7efdf3e7efdf3e7efdf3e7efdf3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L9D64M1 : Mask (Guard 128 52) 58 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 43 0x7af5ebd7af5ebd7af5ebd7af5ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L11D64M1 : Mask (Guard 128 52) 58 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 43 0x78f1e3c78f1e3c78f1e3c78f1e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L7D32M1 : Mask (Guard 128 52) 58 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 43 0x7cf9ebd7cf9ebd7cf9ebd7cf9ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L9D32M1 : Mask (Guard 128 52) 58 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 43 0x78f1e3c78f1e3c78f1e3c78f1e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L11D32M1 : Mask (Guard 128 52) 58 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 42 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L13D32M1 : Mask (Guard 128 52) 58 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 42 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU58L15D32M1 : Mask (Guard 128 52) 58 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 42 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face58 : Face (Guard 128 52) 58 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 512) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU58L1D1024M1
    (Mask.halves (l := 1) (d := 1024) (m := 60671) (by decide)
    (Mask.merge (m := 60671)
    guardU58L1D2048M2
    guardU58L1D2048M3 (by decide +kernel))
    (Mask.merge (m := 60671)
    guardU58L3D2048M2
    guardU58L3D2048M3 (by decide +kernel))) (by decide +kernel))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU58L3D1024M4
    guardU58L3D1024M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU58L3D1024M6
    guardU58L3D1024M7 (by decide +kernel)) (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 13305)
    (Mask.merge (m := 4433)
    guardU58L3D512M4
    guardU58L3D512M5 (by decide +kernel))
    (Mask.merge (m := 8872)
    guardU58L3D512M6
    guardU58L3D512M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 3) (d := 512) (m := 52230) (by decide)
    (Mask.merge (m := 52230)
    guardU58L5D1024M2
    guardU58L5D1024M3 (by decide +kernel))
    guardU58L7D1024M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU58L5D512M4
    guardU58L5D512M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU58L5D512M6
    guardU58L5D512M7 (by decide +kernel)) (by decide +kernel))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU58L7D512M4
    guardU58L7D512M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU58L7D512M6
    guardU58L7D512M7 (by decide +kernel)) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 14331)
    (Mask.merge (m := 5457)
    guardU58L5D256M4
    guardU58L5D256M5 (by decide +kernel))
    (Mask.merge (m := 8874)
    guardU58L5D256M6
    guardU58L5D256M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 51204) (by decide)
    guardU58L9D512M1
    guardU58L11D512M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU58L7D256M4
    guardU58L7D256M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU58L7D256M6
    guardU58L7D256M7 (by decide +kernel)) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU58L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 61406) (by decide)
    (Mask.merge (m := 61406)
    (Mask.merge (m := 17748)
    guardU58L9D256M4
    guardU58L9D256M5 (by decide +kernel))
    (Mask.merge (m := 43658)
    guardU58L9D256M6
    guardU58L9D256M7 (by decide +kernel)) (by decide +kernel))
    guardU58L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU58L7D128M4
    guardU58L7D128M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU58L7D128M6
    guardU58L7D128M7 (by decide +kernel)) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU58L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 65502) (by decide)
    guardU58L9D128M1
    guardU58L11D128M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU58L7D64M4
    guardU58L7D64M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU58L7D64M6
    guardU58L7D64M7 (by decide +kernel)) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU58L9D64M1
    guardU58L11D64M1)
    guardU58L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU58L9D32M1
    guardU58L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU58L13D32M1
    guardU58L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
