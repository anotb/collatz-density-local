module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 52 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L1D1024M4 : Mask (Guard 128 52) 52 1 1024 4369 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 43 0x72e5cb972e5cb972e5cb972e5cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L1D1024M5 : Mask (Guard 128 52) 52 1 1024 17476 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 43 0x72e5cb972e5cb972e5cb972e5cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L1D1024M6 : Mask (Guard 128 52) 52 1 1024 8738 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 43 0x72e5cb972e5cb972e5cb972e5cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L1D1024M7 : Mask (Guard 128 52) 52 1 1024 34952 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 43 0x72e5cb972e5cb972e5cb972e5cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L3D1024M1 : Mask (Guard 128 52) 52 3 1024 65535 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 43 0x70e1bb770e1bb770e1bb770e1bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L3D512M2 : Mask (Guard 128 52) 52 3 512 21777 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 42 0x72e5cb872e5cb90001cb87201cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L3D512M6 : Mask (Guard 128 52) 52 3 512 8738 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 42 0x72e5cb872e5cb90001cb87201cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L3D512M7 : Mask (Guard 128 52) 52 3 512 34824 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 42 0x72e5cb872e5cb90001cb87201cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L5D1024M1 : Mask (Guard 128 52) 52 5 1024 196 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 42 0x70e000000e0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L7D1024M1 : Mask (Guard 128 52) 52 7 1024 196 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 42 0x70e000000e0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L3D256M2 : Mask (Guard 128 52) 52 3 256 16401 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 42 0x72e5c8000000000001cb90001cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L3D256M3 : Mask (Guard 128 52) 52 3 256 40994 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 42 0x72e5c8000000000001cb90001cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L5D512M2 : Mask (Guard 128 52) 52 5 512 5444 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 42 0x3870e1c3870e000070e0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L5D512M3 : Mask (Guard 128 52) 52 5 512 2696 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 42 0x3870e1c3870e000070e0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L7D512M1 : Mask (Guard 128 52) 52 7 512 8140 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 42 0x3770e1bb770e000070e0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L5D256M2 : Mask (Guard 128 52) 52 5 256 21781 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 41 0x72e5c3872e5cb80001c3800e5cb8
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L5D256M3 : Mask (Guard 128 52) 52 5 256 43554 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 41 0x72e5c3872e5cb80001c3800e5cb8
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L9D512M1 : Mask (Guard 128 52) 52 9 512 200 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 41 0x70e00007000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L11D512M1 : Mask (Guard 128 52) 52 11 512 200 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 41 0x70e00007000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L7D256M1 : Mask (Guard 128 52) 52 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 41 0x70e1bb770e1bb770e1bb770e1bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L5D128M2 : Mask (Guard 128 52) 52 5 128 20757 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 41 0x72e5c397201cb87201c3900e5cb8
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L5D128M3 : Mask (Guard 128 52) 52 5 128 43682 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 41 0x72e5c397201cb87201c3900e5cb8
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L9D256M1 : Mask (Guard 128 52) 52 9 256 1096 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 41 0xe000000e00007000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L11D256M1 : Mask (Guard 128 52) 52 11 256 1096 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 41 0xdc00000dc0006e00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L7D128M2 : Mask (Guard 128 52) 52 7 128 21845 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 40 0x70e5bb772e5bb770e5bb772e5bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L7D128M3 : Mask (Guard 128 52) 52 7 128 43690 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 40 0x70e5bb772e5bb770e5bb772e5bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L5D64M2 : Mask (Guard 128 52) 52 5 64 273 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 40 0x1c80000003900000390001cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L5D64M3 : Mask (Guard 128 52) 52 5 64 8194 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 40 0x1c80000003900000390001cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L9D128M1 : Mask (Guard 128 52) 52 9 128 57068 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 40 0x70e003770e1b8070e1b8070e0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L11D128M1 : Mask (Guard 128 52) 52 11 128 57068 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 40 0x6cd80366cd9b006cd9b006cd8000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L7D64M1 : Mask (Guard 128 52) 52 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 40 0x70e1bb770e1bb770e1bb770e1bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L9D64M1 : Mask (Guard 128 52) 52 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 39 0x6cd9b366cd9b366cd9b366cd9b36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L11D64M1 : Mask (Guard 128 52) 52 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 39 0x6ad5ab56ad5ab56ad5ab56ad5ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L7D32M1 : Mask (Guard 128 52) 52 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 39 0x70e1bb770e1bb770e1bb770e1bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L9D32M1 : Mask (Guard 128 52) 52 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 39 0x6ad5ab56ad5ab56ad5ab56ad5ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L11D32M1 : Mask (Guard 128 52) 52 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 39 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L13D32M1 : Mask (Guard 128 52) 52 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 38 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU52L15D32M1 : Mask (Guard 128 52) 52 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 38 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face52 : Face (Guard 128 52) 52 1 1 1 4 :=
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
    guardU52L1D1024M4
    guardU52L1D1024M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU52L1D1024M6
    guardU52L1D1024M7 (by decide +kernel)) (by decide +kernel))
    guardU52L3D1024M1)
    (Mask.merge (m := 65535) (Mask.merge (m := 65339)
    guardU52L3D512M2
    (Mask.merge (m := 43562)
    guardU52L3D512M6
    guardU52L3D512M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 3) (d := 512) (m := 196) (by decide)
    guardU52L5D1024M1
    guardU52L7D1024M1) (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 57395)
    guardU52L3D256M2
    guardU52L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 8140) (by decide)
    (Mask.merge (m := 8140)
    guardU52L5D512M2
    guardU52L5D512M3 (by decide +kernel))
    guardU52L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 65335)
    guardU52L5D256M2
    guardU52L5D256M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 200) (by decide)
    guardU52L9D512M1
    guardU52L11D512M1) (by decide +kernel))
    guardU52L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 64439)
    guardU52L5D128M2
    guardU52L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 1096) (by decide)
    guardU52L9D256M1
    guardU52L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU52L7D128M2
    guardU52L7D128M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 8467)
    guardU52L5D64M2
    guardU52L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 57068) (by decide)
    guardU52L9D128M1
    guardU52L11D128M1) (by decide +kernel))
    guardU52L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU52L9D64M1
    guardU52L11D64M1)
    guardU52L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU52L9D32M1
    guardU52L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU52L13D32M1
    guardU52L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
