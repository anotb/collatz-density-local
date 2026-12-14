module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 51 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L1D1024M2 : Mask (Guard 128 52) 51 1 1024 21845 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 43 0x6eddbb76eddbb76eddbb76eddbb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L1D1024M3 : Mask (Guard 128 52) 51 1 1024 43690 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 43 0x6eddbb76eddbb76eddbb76eddbb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L3D1024M1 : Mask (Guard 128 52) 51 3 1024 65535 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 42 0x6eddbb66eddbb66eddbb66eddbb6
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L3D512M2 : Mask (Guard 128 52) 51 3 512 21845 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 42 0x70e1bb770e1bb770e1bb770e1bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L3D512M3 : Mask (Guard 128 52) 51 3 512 43690 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 42 0x70e1bb770e1bb770e1bb770e1bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L3D256M2 : Mask (Guard 128 52) 51 3 256 17 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 41 0x1c0000000000001c380001c38
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L3D256M3 : Mask (Guard 128 52) 51 3 256 8226 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 41 0x1c0000000000001c380001c38
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L5D512M2 : Mask (Guard 128 52) 51 5 512 21828 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 41 0x6ee00376eddbb76ee00006edc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L5D512M3 : Mask (Guard 128 52) 51 5 512 35464 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 41 0x6ee00376eddbb76ee00006edc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L7D512M1 : Mask (Guard 128 52) 51 7 512 57292 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 41 0x6edc0366eddb366edc0006edc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L5D256M2 : Mask (Guard 128 52) 51 5 256 21845 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 41 0x70e1bb770e1bb770e1bb770e1bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L5D256M3 : Mask (Guard 128 52) 51 5 256 43690 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 41 0x70e1bb770e1bb770e1bb770e1bb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L7D256M2 : Mask (Guard 128 52) 51 7 256 21845 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 40 0x6ee1b3670ddb366ee1b3670ddb36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L7D256M3 : Mask (Guard 128 52) 51 7 256 43690 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 40 0x6ee1b3670ddb366ee1b3670ddb36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L5D128M2 : Mask (Guard 128 52) 51 5 128 20757 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 40 0x70e1c387001c377001c3800e1c37
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L5D128M6 : Mask (Guard 128 52) 51 5 128 8738 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 40 0x70e1c387001c377001c3800e1c37
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L5D128M7 : Mask (Guard 128 52) 51 5 128 34944 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 40 0x70e1c387001c377001c3800e1c37
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L9D256M1 : Mask (Guard 128 52) 51 9 256 1096 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 40 0xdc00000dc0006e00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L11D256M1 : Mask (Guard 128 52) 51 11 256 1096 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 40 0xd800000d80006c00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L7D128M1 : Mask (Guard 128 52) 51 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 40 0x6eddb366eddb366eddb366eddb36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L5D64M2 : Mask (Guard 128 52) 51 5 64 272 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 39 0x1c000001c3800000380001c00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L5D64M3 : Mask (Guard 128 52) 51 5 64 8706 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 39 0x1c000001c3800000380001c00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L9D128M1 : Mask (Guard 128 52) 51 9 128 56557 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 39 0x6edc0366edc0006eddb006edc036
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L11D128M1 : Mask (Guard 128 52) 51 11 128 56557 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 39 0x6ad40356ad40006ad5a806ad4035
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L7D64M1 : Mask (Guard 128 52) 51 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 39 0x6eddb366eddb366eddb366eddb36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L9D64M1 : Mask (Guard 128 52) 51 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 39 0x6ad5ab56ad5ab56ad5ab56ad5ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L11D64M1 : Mask (Guard 128 52) 51 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 39 0x68d1a3468d1a3468d1a3468d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L7D32M1 : Mask (Guard 128 52) 51 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 38 0x6eddb366eddb366eddb366eddb36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L9D32M1 : Mask (Guard 128 52) 51 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 38 0x68d1a3468d1a3468d1a3468d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L11D32M1 : Mask (Guard 128 52) 51 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 38 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L13D32M1 : Mask (Guard 128 52) 51 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 38 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU51L15D32M1 : Mask (Guard 128 52) 51 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 38 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face51 : Face (Guard 128 52) 51 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 512) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    guardU51L1D1024M2
    guardU51L1D1024M3 (by decide +kernel))
    guardU51L3D1024M1)
    (Mask.merge (m := 65535)
    guardU51L3D512M2
    guardU51L3D512M3 (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 8243)
    guardU51L3D256M2
    guardU51L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 57292) (by decide)
    (Mask.merge (m := 57292)
    guardU51L5D512M2
    guardU51L5D512M3 (by decide +kernel))
    guardU51L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    guardU51L5D256M2
    guardU51L5D256M3 (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU51L7D256M2
    guardU51L7D256M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 64439)
    guardU51L5D128M2
    (Mask.merge (m := 43682)
    guardU51L5D128M6
    guardU51L5D128M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 1096) (by decide)
    guardU51L9D256M1
    guardU51L11D256M1) (by decide +kernel))
    guardU51L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 8978)
    guardU51L5D64M2
    guardU51L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 56557) (by decide)
    guardU51L9D128M1
    guardU51L11D128M1) (by decide +kernel))
    guardU51L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU51L9D64M1
    guardU51L11D64M1)
    guardU51L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU51L9D32M1
    guardU51L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU51L13D32M1
    guardU51L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
