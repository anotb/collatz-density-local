module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 53 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L1D1024M4 : Mask (Guard 128 52) 53 1 1024 4369 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 44 0x74e9cba74e9d3a74e9cba74e9d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L1D1024M5 : Mask (Guard 128 52) 53 1 1024 17476 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 44 0x74e9cba74e9d3a74e9cba74e9d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L1D1024M6 : Mask (Guard 128 52) 53 1 1024 8738 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 44 0x74e9cba74e9d3a74e9cba74e9d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L1D1024M7 : Mask (Guard 128 52) 53 1 1024 34952 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 44 0x74e9cba74e9d3a74e9cba74e9d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L3D1024M2 : Mask (Guard 128 52) 53 3 1024 21845 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 43 0x72e5cb972e5cb972e5cb972e5cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L3D1024M3 : Mask (Guard 128 52) 53 3 1024 43690 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 43 0x72e5cb972e5cb972e5cb972e5cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L3D512M2 : Mask (Guard 128 52) 53 3 512 21845 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 43 0x74e9cb974e9cb900e9cb974e9cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L3D512M3 : Mask (Guard 128 52) 53 3 512 43562 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 43 0x74e9cb974e9cb900e9cb974e9cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D1024M1 : Mask (Guard 128 52) 53 5 1024 128 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 43 0x72000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L7D1024M1 : Mask (Guard 128 52) 53 7 1024 128 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 43 0x72000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L3D256M1 : Mask (Guard 128 52) 53 3 256 2 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 42 0x1d00
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D512M2 : Mask (Guard 128 52) 53 5 512 21845 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 42 0x74e9cb974e9cb900e9cb974e8039
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D512M3 : Mask (Guard 128 52) 53 5 512 43560 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 42 0x74e9cb974e9cb900e9cb974e8039
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L9D1024M1 : Mask (Guard 128 52) 53 9 1024 128 :=
  Bank.cover (T := guardL9D1024) guardL9D1024Ready 43 0x70000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L11D1024M1 : Mask (Guard 128 52) 53 11 1024 128 :=
  Bank.cover (T := guardL11D1024) guardL11D1024Ready 42 0x72000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L7D512M1 : Mask (Guard 128 52) 53 7 512 65533 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 42 0x72e5c3872e5c3872e5c3872e4038
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D256M2 : Mask (Guard 128 52) 53 5 256 21781 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 42 0x74e9cb974e9cb90001cb974e9cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D256M3 : Mask (Guard 128 52) 53 5 256 43562 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 42 0x74e9cb974e9cb90001cb974e9cb9
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L9D512M1 : Mask (Guard 128 52) 53 9 512 192 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 42 0x72e40000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L11D512M1 : Mask (Guard 128 52) 53 11 512 192 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 42 0x72e40000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L7D256M1 : Mask (Guard 128 52) 53 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 42 0x72e5c3872e5c3872e5c3872e5c38
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D128M2 : Mask (Guard 128 52) 53 5 128 20753 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 41 0x74e9d3a740003a0001d3a0001d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D128M6 : Mask (Guard 128 52) 53 5 128 8226 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 41 0x74e9d3a740003a0001d3a0001d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D128M7 : Mask (Guard 128 52) 53 5 128 34816 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 41 0x74e9d3a740003a0001d3a0001d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L9D256M1 : Mask (Guard 128 52) 53 9 256 1740 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 41 0xe5c0072e400072e4000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L11D256M1 : Mask (Guard 128 52) 53 11 256 1740 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 41 0xe5c0072e400072e4000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L7D128M1 : Mask (Guard 128 52) 53 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 41 0x72e5c3872e5c3872e5c3872e5c38
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D64M2 : Mask (Guard 128 52) 53 5 64 16657 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 41 0xe9d00740003a0001d3a0001d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L5D64M3 : Mask (Guard 128 52) 53 5 64 10274 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 41 0xe9d00740003a0001d3a0001d3a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L9D128M1 : Mask (Guard 128 52) 53 9 128 38604 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 41 0x700003800e1c0070e000070e0000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L11D128M1 : Mask (Guard 128 52) 53 11 128 38604 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 41 0x6e0003700ddb806edc0006edc000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L7D64M1 : Mask (Guard 128 52) 53 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 40 0x72e5c3872e5c3872e5c3872e5c38
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L9D64M1 : Mask (Guard 128 52) 53 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 40 0x6eddbb76eddbb76eddbb76eddbb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L11D64M1 : Mask (Guard 128 52) 53 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 40 0x6cd9b366cd9b366cd9b366cd9b36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L7D32M1 : Mask (Guard 128 52) 53 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 40 0x72e5c3872e5c3872e5c3872e5c38
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L9D32M1 : Mask (Guard 128 52) 53 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 39 0x6eddbb76eddbb76eddbb76eddbb7
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L11D32M1 : Mask (Guard 128 52) 53 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 39 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L13D32M1 : Mask (Guard 128 52) 53 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 39 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU53L15D32M1 : Mask (Guard 128 52) 53 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 39 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face53 : Face (Guard 128 52) 53 1 1 1 4 :=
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
    guardU53L1D1024M4
    guardU53L1D1024M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU53L1D1024M6
    guardU53L1D1024M7 (by decide +kernel)) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU53L3D1024M2
    guardU53L3D1024M3 (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 65407)
    guardU53L3D512M2
    guardU53L3D512M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 512) (m := 128) (by decide)
    guardU53L5D1024M1
    guardU53L7D1024M1) (by decide +kernel)))
    (Mask.merge (m := 65535) guardU53L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 65533) (by decide)
    (Mask.merge (m := 65533) (Mask.merge (m := 65405)
    guardU53L5D512M2
    guardU53L5D512M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 512) (m := 128) (by decide)
    guardU53L9D1024M1
    guardU53L11D1024M1) (by decide +kernel))
    guardU53L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 65343)
    guardU53L5D256M2
    guardU53L5D256M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 192) (by decide)
    guardU53L9D512M1
    guardU53L11D512M1) (by decide +kernel))
    guardU53L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 63795)
    guardU53L5D128M2
    (Mask.merge (m := 43042)
    guardU53L5D128M6
    guardU53L5D128M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 1740) (by decide)
    guardU53L9D256M1
    guardU53L11D256M1) (by decide +kernel))
    guardU53L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 26931)
    guardU53L5D64M2
    guardU53L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 38604) (by decide)
    guardU53L9D128M1
    guardU53L11D128M1) (by decide +kernel))
    guardU53L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU53L9D64M1
    guardU53L11D64M1)
    guardU53L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU53L9D32M1
    guardU53L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU53L13D32M1
    guardU53L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
