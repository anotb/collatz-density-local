module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 56 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L1D1024M4 : Mask (Guard 128 52) 56 1 1024 4369 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 46 0x7af5ebd7af5ebd7af5ebd7af5ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L1D1024M5 : Mask (Guard 128 52) 56 1 1024 17476 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 46 0x7af5ebd7af5ebd7af5ebd7af5ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L1D1024M6 : Mask (Guard 128 52) 56 1 1024 8738 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 46 0x7af5ebd7af5ebd7af5ebd7af5ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L1D1024M7 : Mask (Guard 128 52) 56 1 1024 34952 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 46 0x7af5ebd7af5ebd7af5ebd7af5ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L3D1024M2 : Mask (Guard 128 52) 56 3 1024 21845 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 45 0x7af5e3c7af5e3c7af5e3c7af5e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L3D1024M3 : Mask (Guard 128 52) 56 3 1024 43690 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 45 0x7af5e3c7af5e3c7af5e3c7af5e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L3D512M4 : Mask (Guard 128 52) 56 3 512 4369 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 45 0x7a01ebd00f5ebd7af5ebd7a01ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L3D512M5 : Mask (Guard 128 52) 56 3 512 1088 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 45 0x7a01ebd00f5ebd7af5ebd7a01ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L3D512M6 : Mask (Guard 128 52) 56 3 512 8738 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 45 0x7a01ebd00f5ebd7af5ebd7a01ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L3D512M7 : Mask (Guard 128 52) 56 3 512 32904 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 45 0x7a01ebd00f5ebd7af5ebd7a01ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L5D1024M1 : Mask (Guard 128 52) 56 5 1024 18436 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 45 0xf00007800000000000000f0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D1024M1 : Mask (Guard 128 52) 56 7 1024 18436 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 45 0xf00007800000000000000f0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L5D512M2 : Mask (Guard 128 52) 56 5 512 21841 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 44 0x7af5e3c00f5e3c7af5e3c7a01e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L5D512M3 : Mask (Guard 128 52) 56 5 512 41642 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 44 0x7af5e3c00f5e3c7af5e3c7a01e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L9D1024M1 : Mask (Guard 128 52) 56 9 1024 2052 :=
  Bank.cover (T := guardL9D1024) guardL9D1024Ready 44 0x7800000000000000f0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L11D1024M1 : Mask (Guard 128 52) 56 11 1024 2052 :=
  Bank.cover (T := guardL11D1024) guardL11D1024Ready 44 0x7800000000000000f0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D512M2 : Mask (Guard 128 52) 56 7 512 21845 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 44 0x78f5e3c7af5e3c78f5e3c7af5e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D512M3 : Mask (Guard 128 52) 56 7 512 43690 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 44 0x78f5e3c7af5e3c78f5e3c7af5e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L5D256M4 : Mask (Guard 128 52) 56 5 256 4369 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 44 0x7af5ebd00f5e3c00f5ebd7a01e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L5D256M5 : Mask (Guard 128 52) 56 5 256 17472 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 44 0x7af5ebd00f5e3c00f5ebd7a01e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L5D256M3 : Mask (Guard 128 52) 56 5 256 41514 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 44 0x7af5ebd00f5e3c00f5ebd7a01e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L9D512M1 : Mask (Guard 128 52) 56 9 512 2180 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 44 0x7800000780000000f0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L11D512M1 : Mask (Guard 128 52) 56 11 512 2180 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 44 0x7800000780000000f0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D256M2 : Mask (Guard 128 52) 56 7 256 21841 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 43 0x7af5e3c7af5e3c7af5e3c7a01e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D256M3 : Mask (Guard 128 52) 56 7 256 43690 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 43 0x7af5e3c7af5e3c7af5e3c7a01e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L13D512M1 : Mask (Guard 128 52) 56 13 512 4 :=
  Bank.cover (T := guardL13D512) guardL13D512Ready 44 0xf0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L15D512M1 : Mask (Guard 128 52) 56 15 512 4 :=
  Bank.cover (T := guardL15D512) guardL15D512Ready 43 0xf0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L5D128M2 : Mask (Guard 128 52) 56 5 128 5137 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 43 0x7a0003d00f5e800001ebd0001ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L5D128M3 : Mask (Guard 128 52) 56 5 128 33314 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 43 0x7a0003d00f5e800001ebd0001ebd
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L9D256M1 : Mask (Guard 128 52) 56 9 256 27084 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 43 0xf1d80780003b78f000078f0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L11D256M1 : Mask (Guard 128 52) 56 11 256 27084 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 43 0xf1d80780003b78f000078f0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D128M2 : Mask (Guard 128 52) 56 7 128 21845 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 43 0x7af1e3c7af5e3c7af1e3c7af5e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D128M3 : Mask (Guard 128 52) 56 7 128 43690 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 43 0x7af1e3c7af5e3c7af1e3c7af5e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L9D128M1 : Mask (Guard 128 52) 56 9 128 65535 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 43 0x78f1dbb78f1dbb78f1dbb78f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L11D128M1 : Mask (Guard 128 52) 56 11 128 65535 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 42 0x76eddbb76eddbb76eddbb76eddbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D64M2 : Mask (Guard 128 52) 56 7 64 21845 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 42 0x7af5dbb78f5dbb7af5dbb78f5dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D64M3 : Mask (Guard 128 52) 56 7 64 43690 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 42 0x7af5dbb78f5dbb7af5dbb78f5dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L9D64M1 : Mask (Guard 128 52) 56 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 42 0x76eddbb76eddbb76eddbb76eddbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L11D64M1 : Mask (Guard 128 52) 56 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 42 0x74e9d3a74e9d3a74e9d3a74e9d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L7D32M1 : Mask (Guard 128 52) 56 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 42 0x78f1dbb78f1dbb78f1dbb78f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L9D32M1 : Mask (Guard 128 52) 56 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 41 0x74e9d3a74e9d3a74e9d3a74e9d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L11D32M1 : Mask (Guard 128 52) 56 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 41 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L13D32M1 : Mask (Guard 128 52) 56 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 41 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU56L15D32M1 : Mask (Guard 128 52) 56 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 41 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face56 : Face (Guard 128 52) 56 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 512) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU56L1D1024M4
    guardU56L1D1024M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU56L1D1024M6
    guardU56L1D1024M7 (by decide +kernel)) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU56L3D1024M2
    guardU56L3D1024M3 (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 47099)
    (Mask.merge (m := 5457)
    guardU56L3D512M4
    guardU56L3D512M5 (by decide +kernel))
    (Mask.merge (m := 41642)
    guardU56L3D512M6
    guardU56L3D512M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 3) (d := 512) (m := 18436) (by decide)
    guardU56L5D1024M1
    guardU56L7D1024M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 63483)
    guardU56L5D512M2
    guardU56L5D512M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 512) (m := 2052) (by decide)
    guardU56L9D1024M1
    guardU56L11D1024M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU56L7D512M2
    guardU56L7D512M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 63355)
    (Mask.merge (m := 21841)
    guardU56L5D256M4
    guardU56L5D256M5 (by decide +kernel))
    guardU56L5D256M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 2180) (by decide)
    guardU56L9D512M1
    guardU56L11D512M1) (by decide +kernel))
    (Mask.merge (m := 65535) (Mask.merge (m := 65531)
    guardU56L7D256M2
    guardU56L7D256M3 (by decide +kernel))
    (Mask.halves (l := 7) (d := 256) (m := 4) (by decide)
    guardU56L13D512M1
    guardU56L15D512M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 38451)
    guardU56L5D128M2
    guardU56L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 27084) (by decide)
    guardU56L9D256M1
    guardU56L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU56L7D128M2
    guardU56L7D128M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 64) (m := 65535) (by decide)
    guardU56L9D128M1
    guardU56L11D128M1)
    (Mask.merge (m := 65535)
    guardU56L7D64M2
    guardU56L7D64M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU56L9D64M1
    guardU56L11D64M1)
    guardU56L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU56L9D32M1
    guardU56L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU56L13D32M1
    guardU56L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
