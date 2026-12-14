module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 47, 48 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L1D512M2 : Mask (Guard 128 52) 47 1 512 277 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 40 0x1a006801a34680003400d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L1D512M3 : Mask (Guard 128 52) 47 1 512 10882 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 40 0x1a006801a34680003400d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L1D1024M1 : Mask (Guard 128 52) 47 1 1024 54376 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 40 0x66cc03300cc00000cd9806600000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L3D1024M1 : Mask (Guard 128 52) 47 3 1024 54376 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 40 0x64c803200c800000c99006400000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L3D512M2 : Mask (Guard 128 52) 47 3 512 21845 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 39 0x66cd9b366d19b366cd9b366d19b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L3D512M3 : Mask (Guard 128 52) 47 3 512 43690 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 39 0x66cd9b366d19b366cd9b366d19b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L3D256M1 : Mask (Guard 128 52) 47 3 256 8976 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 38 0x1a000001a3400000340000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L5D512M1 : Mask (Guard 128 52) 47 5 512 56559 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 39 0x66cc03266cc00066cd90066cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L7D512M1 : Mask (Guard 128 52) 47 7 512 56559 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 38 0x66cc03266cc00066cd90066cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L5D256M2 : Mask (Guard 128 52) 47 5 256 21845 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 38 0x68d19b368d19b368d19b368d19b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L5D256M3 : Mask (Guard 128 52) 47 5 256 43690 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 38 0x68d19b368d19b368d19b368d19b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L7D256M1 : Mask (Guard 128 52) 47 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 38 0x66cd93266cd93266cd93266cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L5D128M2 : Mask (Guard 128 52) 47 5 128 4437 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 37 0x19b30001a3468d19b368d0034
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L5D128M3 : Mask (Guard 128 52) 47 5 128 8872 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 37 0x19b30001a3468d19b368d0034
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L9D256M1 : Mask (Guard 128 52) 47 9 256 52226 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 38 0x64c800064c800000000000001900
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L11D256M1 : Mask (Guard 128 52) 47 11 256 52226 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 37 0x64c800064c800000000000001900
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L7D128M1 : Mask (Guard 128 52) 47 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 37 0x66cd93266cd93266cd93266cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L5D64M2 : Mask (Guard 128 52) 47 5 64 4433 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 37 0x19b40001a3468d19b46800034
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L5D64M3 : Mask (Guard 128 52) 47 5 64 8872 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 37 0x19b40001a3468d19b46800034
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L9D128M1 : Mask (Guard 128 52) 47 9 128 52230 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 37 0x64c800064c8000000000000c9900
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L11D128M1 : Mask (Guard 128 52) 47 11 128 52230 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 37 0x62c400062c4000000000000c5880
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L7D64M1 : Mask (Guard 128 52) 47 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 36 0x66cd93266cd93266cd93266cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L9D64M1 : Mask (Guard 128 52) 47 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 36 0x62c58b162c58b162c58b162c58b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L11D64M1 : Mask (Guard 128 52) 47 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 36 0x60c183060c183060c183060c1830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L7D32M1 : Mask (Guard 128 52) 47 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 36 0x64cd93264cd93264cd93264cd932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L9D32M1 : Mask (Guard 128 52) 47 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 36 0x60c183060c183060c183060c1830
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L11D32M1 : Mask (Guard 128 52) 47 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 35 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L13D32M1 : Mask (Guard 128 52) 47 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 35 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU47L15D32M1 : Mask (Guard 128 52) 47 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 35 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face47 : Face (Guard 128 52) 47 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 11159)
    guardU47L1D512M2
    guardU47L1D512M3 (by decide +kernel))
    (Mask.halves (l := 1) (d := 512) (m := 54376) (by decide)
    guardU47L1D1024M1
    guardU47L3D1024M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU47L3D512M2
    guardU47L3D512M3 (by decide +kernel)))
    (Mask.merge (m := 65535) guardU47L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 56559) (by decide)
    guardU47L5D512M1
    guardU47L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    guardU47L5D256M2
    guardU47L5D256M3 (by decide +kernel))
    guardU47L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 13309)
    guardU47L5D128M2
    guardU47L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 52226) (by decide)
    guardU47L9D256M1
    guardU47L11D256M1) (by decide +kernel))
    guardU47L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 13305)
    guardU47L5D64M2
    guardU47L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 52230) (by decide)
    guardU47L9D128M1
    guardU47L11D128M1) (by decide +kernel))
    guardU47L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU47L9D64M1
    guardU47L11D64M1)
    guardU47L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU47L9D32M1
    guardU47L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU47L13D32M1
    guardU47L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L1D1024M2 : Mask (Guard 128 52) 48 1 1024 21845 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 41 0x68d1a3468d1a3468d1a3468d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L1D1024M3 : Mask (Guard 128 52) 48 1 1024 43690 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 41 0x68d1a3468d1a3468d1a3468d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L3D1024M1 : Mask (Guard 128 52) 48 3 1024 65535 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 40 0x68d19b368d19b368d19b368d19b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L3D512M2 : Mask (Guard 128 52) 48 3 512 21845 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 40 0x68d1a3468d1a3468d1a3468d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L3D512M3 : Mask (Guard 128 52) 48 3 512 43690 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 40 0x68d1a3468d1a3468d1a3468d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L3D256M2 : Mask (Guard 128 52) 48 3 256 276 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 39 0x1a806a01ab56a0003500d5a80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L3D256M3 : Mask (Guard 128 52) 48 3 256 10882 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 39 0x1a806a01ab56a0003500d5a80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L5D512M1 : Mask (Guard 128 52) 48 5 512 54377 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 39 0x68d003300d000000d19806800033
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L7D512M1 : Mask (Guard 128 52) 48 7 512 54377 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 39 0x68d003300d000000d19806800033
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L5D256M2 : Mask (Guard 128 52) 48 5 256 21845 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 39 0x6ad19b368d59b36ad19b368d59b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L5D256M3 : Mask (Guard 128 52) 48 5 256 43690 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 39 0x6ad19b368d59b36ad19b368d59b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L7D256M1 : Mask (Guard 128 52) 48 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 38 0x68d19b368d19b368d19b368d19b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L5D128M2 : Mask (Guard 128 52) 48 5 128 4437 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 38 0x1a346a01a356ad5a346ad5a35
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L5D128M3 : Mask (Guard 128 52) 48 5 128 10922 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 38 0x1a346a01a356ad5a346ad5a35
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L9D256M1 : Mask (Guard 128 52) 48 9 256 50176 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 38 0x68d000000d000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L11D256M1 : Mask (Guard 128 52) 48 11 256 50176 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 38 0x66cc00000cc00000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L7D128M1 : Mask (Guard 128 52) 48 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 38 0x68d19b368d19b368d19b368d19b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L5D64M1 : Mask (Guard 128 52) 48 5 64 13056 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 37 0x1ab50001ab500000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L9D128M1 : Mask (Guard 128 52) 48 9 128 52479 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 38 0x66cc00066cc00066cd9b366cd9b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L11D128M1 : Mask (Guard 128 52) 48 11 128 52479 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 37 0x64c800064c800064c993264c9932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L7D64M1 : Mask (Guard 128 52) 48 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 37 0x68d19b368d19b368d19b368d19b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L9D64M1 : Mask (Guard 128 52) 48 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 37 0x64c993264c993264c993264c9932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L11D64M1 : Mask (Guard 128 52) 48 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 37 0x62c58b162c58b162c58b162c58b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L7D32M1 : Mask (Guard 128 52) 48 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 36 0x68d19b368d19b368d19b368d19b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L9D32M1 : Mask (Guard 128 52) 48 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 36 0x62c58b162c58b162c58b162c58b1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L11D32M1 : Mask (Guard 128 52) 48 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 36 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L13D32M1 : Mask (Guard 128 52) 48 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 36 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU48L15D32M1 : Mask (Guard 128 52) 48 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 36 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face48 : Face (Guard 128 52) 48 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 512) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    guardU48L1D1024M2
    guardU48L1D1024M3 (by decide +kernel))
    guardU48L3D1024M1)
    (Mask.merge (m := 65535)
    guardU48L3D512M2
    guardU48L3D512M3 (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 11158)
    guardU48L3D256M2
    guardU48L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 54377) (by decide)
    guardU48L5D512M1
    guardU48L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    guardU48L5D256M2
    guardU48L5D256M3 (by decide +kernel))
    guardU48L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 15359)
    guardU48L5D128M2
    guardU48L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 50176) (by decide)
    guardU48L9D256M1
    guardU48L11D256M1) (by decide +kernel))
    guardU48L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU48L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 52479) (by decide)
    guardU48L9D128M1
    guardU48L11D128M1) (by decide +kernel))
    guardU48L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU48L9D64M1
    guardU48L11D64M1)
    guardU48L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU48L9D32M1
    guardU48L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU48L13D32M1
    guardU48L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
