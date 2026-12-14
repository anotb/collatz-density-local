module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 55 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L1D1024M4 : Mask (Guard 128 52) 55 1 1024 4369 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 45 0x7801e3c00f1e3c00f1e3c7801e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L1D1024M5 : Mask (Guard 128 52) 55 1 1024 1088 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 45 0x7801e3c00f1e3c00f1e3c7801e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L1D1024M6 : Mask (Guard 128 52) 55 1 1024 8738 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 45 0x7801e3c00f1e3c00f1e3c7801e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L1D1024M7 : Mask (Guard 128 52) 55 1 1024 32776 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 45 0x7801e3c00f1e3c00f1e3c7801e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L1D2048M1 : Mask (Guard 128 52) 55 1 2048 18564 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 46 0xec0007600000760000000ec000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L3D2048M1 : Mask (Guard 128 52) 55 3 2048 18564 :=
  Bank.cover (T := guardL3D2048) guardL3D2048Ready 45 0xec0007600000760000000ec000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L3D1024M2 : Mask (Guard 128 52) 55 3 1024 21845 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 45 0x76eddbb76eddbb76eddbb76eddbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L3D1024M3 : Mask (Guard 128 52) 55 3 1024 43690 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 45 0x76eddbb76eddbb76eddbb76eddbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L3D512M4 : Mask (Guard 128 52) 55 3 512 4369 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 44 0x7801e3c00f1e3c00f1e3c7801e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L3D512M5 : Mask (Guard 128 52) 55 3 512 1088 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 44 0x7801e3c00f1e3c00f1e3c7801e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L3D512M6 : Mask (Guard 128 52) 55 3 512 8738 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 44 0x7801e3c00f1e3c00f1e3c7801e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L3D512M7 : Mask (Guard 128 52) 55 3 512 32776 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 44 0x7801e3c00f1e3c00f1e3c7801e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D1024M1 : Mask (Guard 128 52) 55 5 1024 18564 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 44 0xec0007600000760000000ec000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L7D1024M1 : Mask (Guard 128 52) 55 7 1024 18564 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 44 0xec0007600000760000000ec000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D512M2 : Mask (Guard 128 52) 55 5 512 21845 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 44 0x78f1dbb78f1dbb78f1dbb78f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D512M3 : Mask (Guard 128 52) 55 5 512 43690 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 44 0x78f1dbb78f1dbb78f1dbb78f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L7D512M2 : Mask (Guard 128 52) 55 7 512 21845 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 43 0x78f1dbb78f1dbb78f1dbb78f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L7D512M3 : Mask (Guard 128 52) 55 7 512 43690 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 43 0x78f1dbb78f1dbb78f1dbb78f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D256M4 : Mask (Guard 128 52) 55 5 256 4369 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 43 0x78f1e3c00f1dbc0001e3c7801dbc
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D256M5 : Mask (Guard 128 52) 55 5 256 17408 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 43 0x78f1e3c00f1dbc0001e3c7801dbc
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D256M3 : Mask (Guard 128 52) 55 5 256 41514 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 43 0x78f1e3c00f1dbc0001e3c7801dbc
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L9D512M1 : Mask (Guard 128 52) 55 9 512 2244 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 43 0x760000076ec00000ec000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L11D512M1 : Mask (Guard 128 52) 55 11 512 2244 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 43 0x760000076ec00000ec000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L7D256M2 : Mask (Guard 128 52) 55 7 256 21845 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 43 0x78eddbb76f1dbb78eddbb76f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L7D256M3 : Mask (Guard 128 52) 55 7 256 43690 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 43 0x78eddbb76f1dbb78eddbb76f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D128M2 : Mask (Guard 128 52) 55 5 128 4113 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 42 0x3c00000000001e3c0001e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D128M3 : Mask (Guard 128 52) 55 5 128 34 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 42 0x3c00000000001e3c0001e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L9D256M1 : Mask (Guard 128 52) 55 9 256 61388 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 43 0x76edd0076edd3a76ec00076ec000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L11D256M1 : Mask (Guard 128 52) 55 11 256 61388 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 42 0x76edd0076edd3a76ec00076ec000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L7D128M2 : Mask (Guard 128 52) 55 7 128 21845 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 42 0x78f1dbb78f1dbb78f1dbb78f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L7D128M3 : Mask (Guard 128 52) 55 7 128 43690 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 42 0x78f1dbb78f1dbb78f1dbb78f1dbb
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D64M2 : Mask (Guard 128 52) 55 5 64 17 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 42 0x1e3c0001e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L5D64M3 : Mask (Guard 128 52) 55 5 64 34 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 42 0x1e3c0001e3c
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L9D128M1 : Mask (Guard 128 52) 55 9 128 65484 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 42 0x76edd3a76edd3a76ec00076ec000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L11D128M1 : Mask (Guard 128 52) 55 11 128 65484 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 42 0x74e9d3a74e9d3a74e800074e8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L7D64M1 : Mask (Guard 128 52) 55 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 42 0x76edd3a76edd3a76edd3a76edd3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L9D64M1 : Mask (Guard 128 52) 55 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 41 0x74e9d3a74e9d3a74e9d3a74e9d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L11D64M1 : Mask (Guard 128 52) 55 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 41 0x72e5cb972e5cb972e5cb972e5cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L7D32M1 : Mask (Guard 128 52) 55 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 41 0x76edd3a76edd3a76edd3a76edd3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L9D32M1 : Mask (Guard 128 52) 55 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 41 0x72e5cb972e5cb972e5cb972e5cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L11D32M1 : Mask (Guard 128 52) 55 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 41 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L13D32M1 : Mask (Guard 128 52) 55 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 40 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU55L15D32M1 : Mask (Guard 128 52) 55 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 40 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face55 : Face (Guard 128 52) 55 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 512) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 46971)
    (Mask.merge (m := 5457)
    guardU55L1D1024M4
    guardU55L1D1024M5 (by decide +kernel))
    (Mask.merge (m := 41514)
    guardU55L1D1024M6
    guardU55L1D1024M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 1) (d := 1024) (m := 18564) (by decide)
    guardU55L1D2048M1
    guardU55L3D2048M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU55L3D1024M2
    guardU55L3D1024M3 (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 46971)
    (Mask.merge (m := 5457)
    guardU55L3D512M4
    guardU55L3D512M5 (by decide +kernel))
    (Mask.merge (m := 41514)
    guardU55L3D512M6
    guardU55L3D512M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 3) (d := 512) (m := 18564) (by decide)
    guardU55L5D1024M1
    guardU55L7D1024M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    guardU55L5D512M2
    guardU55L5D512M3 (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU55L7D512M2
    guardU55L7D512M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 63291)
    (Mask.merge (m := 21777)
    guardU55L5D256M4
    guardU55L5D256M5 (by decide +kernel))
    guardU55L5D256M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 2244) (by decide)
    guardU55L9D512M1
    guardU55L11D512M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU55L7D256M2
    guardU55L7D256M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 4147)
    guardU55L5D128M2
    guardU55L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 61388) (by decide)
    guardU55L9D256M1
    guardU55L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU55L7D128M2
    guardU55L7D128M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 51)
    guardU55L5D64M2
    guardU55L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 65484) (by decide)
    guardU55L9D128M1
    guardU55L11D128M1) (by decide +kernel))
    guardU55L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU55L9D64M1
    guardU55L11D64M1)
    guardU55L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU55L9D32M1
    guardU55L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU55L13D32M1
    guardU55L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
