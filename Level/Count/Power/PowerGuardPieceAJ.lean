module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 50 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L1D512M1 : Mask (Guard 128 52) 50 1 512 18 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 42 0x370001b80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L1D1024M2 : Mask (Guard 128 52) 50 1 1024 21829 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 42 0x6cd9b366cd9b366cd9b006cd8036
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L1D1024M3 : Mask (Guard 128 52) 50 1 1024 43688 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 42 0x6cd9b366cd9b366cd9b006cd8036
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L3D1024M1 : Mask (Guard 128 52) 50 3 1024 65517 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 42 0x6ad5ab56ad5ab56ad5a806ad4035
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L3D512M2 : Mask (Guard 128 52) 50 3 512 21845 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 41 0x6eddb366eddb366eddb366eddb36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L3D512M3 : Mask (Guard 128 52) 50 3 512 43690 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 41 0x6eddb366eddb366eddb366eddb36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L3D256M1 : Mask (Guard 128 52) 50 3 256 8208 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 40 0x1b80000000000000370000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L5D512M1 : Mask (Guard 128 52) 50 5 512 57327 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 41 0x6cd80356cd9ab56cd9a806cd9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L7D512M1 : Mask (Guard 128 52) 50 7 512 57327 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 40 0x6cd80356cd9ab56cd9a806cd9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L5D256M2 : Mask (Guard 128 52) 50 5 256 21845 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 40 0x6eddb366eddb366eddb3600ddb36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L5D256M3 : Mask (Guard 128 52) 50 5 256 43682 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 40 0x6eddb366eddb366eddb3600ddb36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L9D512M1 : Mask (Guard 128 52) 50 9 512 8 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 40 0x6c00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L11D512M1 : Mask (Guard 128 52) 50 11 512 8 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 40 0x6a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L7D256M1 : Mask (Guard 128 52) 50 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 40 0x6cd9ab56cd9ab56cd9ab56cd9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L5D128M2 : Mask (Guard 128 52) 50 5 128 4373 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 39 0x1bb76e01bb76e0003700ddbb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L5D128M3 : Mask (Guard 128 52) 50 5 128 10882 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 39 0x1bb76e01bb76e0003700ddbb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L9D256M1 : Mask (Guard 128 52) 50 9 256 50280 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 39 0x6cd800000d800000d9a806c00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L11D256M1 : Mask (Guard 128 52) 50 11 256 50280 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 39 0x6ad400000d400000d5a806a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L7D128M1 : Mask (Guard 128 52) 50 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 39 0x6cd9ab56cd9ab56cd9ab56cd9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L5D64M2 : Mask (Guard 128 52) 50 5 64 4372 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 39 0x1bb70001bb76e0003700ddb80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L5D64M3 : Mask (Guard 128 52) 50 5 64 8834 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 39 0x1bb70001bb76e0003700ddb80
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L9D128M1 : Mask (Guard 128 52) 50 9 128 52329 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 39 0x6ad40006ad400000d5a806a00035
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L11D128M1 : Mask (Guard 128 52) 50 11 128 52329 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 39 0x68d000068d000000d1a006800034
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L7D64M1 : Mask (Guard 128 52) 50 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 38 0x6cd9ab56cd9ab56cd9ab56cd9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L9D64M1 : Mask (Guard 128 52) 50 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 38 0x68d1a3468d1a3468d1a3468d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L11D64M1 : Mask (Guard 128 52) 50 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 38 0x66cd9b366cd9b366cd9b366cd9b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L7D32M1 : Mask (Guard 128 52) 50 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 38 0x6cd9ab56cd9ab56cd9ab56cd9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L9D32M1 : Mask (Guard 128 52) 50 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 38 0x66cd9b366cd9b366cd9b366cd9b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L11D32M1 : Mask (Guard 128 52) 50 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 37 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L13D32M1 : Mask (Guard 128 52) 50 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 37 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU50L15D32M1 : Mask (Guard 128 52) 50 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 37 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face50 : Face (Guard 128 52) 50 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU50L1D512M1
    (Mask.halves (l := 1) (d := 512) (m := 65517) (by decide)
    (Mask.merge (m := 65517)
    guardU50L1D1024M2
    guardU50L1D1024M3 (by decide +kernel))
    guardU50L3D1024M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU50L3D512M2
    guardU50L3D512M3 (by decide +kernel)))
    (Mask.merge (m := 65535) guardU50L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 57327) (by decide)
    guardU50L5D512M1
    guardU50L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 65527)
    guardU50L5D256M2
    guardU50L5D256M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 8) (by decide)
    guardU50L9D512M1
    guardU50L11D512M1) (by decide +kernel))
    guardU50L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 15255)
    guardU50L5D128M2
    guardU50L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 50280) (by decide)
    guardU50L9D256M1
    guardU50L11D256M1) (by decide +kernel))
    guardU50L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 13206)
    guardU50L5D64M2
    guardU50L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 52329) (by decide)
    guardU50L9D128M1
    guardU50L11D128M1) (by decide +kernel))
    guardU50L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU50L9D64M1
    guardU50L11D64M1)
    guardU50L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU50L9D32M1
    guardU50L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU50L13D32M1
    guardU50L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
