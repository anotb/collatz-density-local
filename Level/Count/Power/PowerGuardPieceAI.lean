module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 49 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L1D512M1 : Mask (Guard 128 52) 49 1 512 16 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 41 0x360000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L1D1024M1 : Mask (Guard 128 52) 49 1 1024 65519 :=
  Bank.cover (T := guardL1D1024) guardL1D1024Ready 42 0x6ad5a356ad5a356ad5a006ad5a35
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L3D1024M1 : Mask (Guard 128 52) 49 3 1024 65519 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 41 0x6ad5a346ad5a346ad5a006ad5a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L3D512M2 : Mask (Guard 128 52) 49 3 512 21845 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 40 0x6cd9ab56cd9ab56cd9ab500d9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L3D512M3 : Mask (Guard 128 52) 49 3 512 43682 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 40 0x6cd9ab56cd9ab56cd9ab500d9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L5D1024M1 : Mask (Guard 128 52) 49 5 1024 8 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 41 0x6800000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L7D1024M1 : Mask (Guard 128 52) 49 7 1024 8 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 40 0x6a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L3D256M2 : Mask (Guard 128 52) 49 3 256 277 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 40 0x1b006c01b366c0003600d9b36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L3D256M3 : Mask (Guard 128 52) 49 3 256 10882 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 40 0x1b006c01b366c0003600d9b36
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L5D512M1 : Mask (Guard 128 52) 49 5 512 54376 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 40 0x6ad403400d400000d5a006a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L7D512M1 : Mask (Guard 128 52) 49 7 512 54376 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 40 0x6ad403400d400000d5a006a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L5D256M2 : Mask (Guard 128 52) 49 5 256 20821 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 39 0x6cd9ab56c01ab56cd9ab500d9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L5D256M3 : Mask (Guard 128 52) 49 5 256 43682 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 39 0x6cd9ab56c01ab56cd9ab500d9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L9D512M1 : Mask (Guard 128 52) 49 9 512 1032 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 39 0xd400000000006a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L11D512M1 : Mask (Guard 128 52) 49 11 512 1032 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 39 0xd400000000006a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L7D256M1 : Mask (Guard 128 52) 49 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 39 0x6ad5a346ad5a346ad5a346ad5a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L5D128M2 : Mask (Guard 128 52) 49 5 128 20821 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 39 0xd9ab56c01ab56cd9ab56cd9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L5D128M3 : Mask (Guard 128 52) 49 5 128 10922 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 39 0xd9ab56c01ab56cd9ab56cd9ab5
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L9D256M1 : Mask (Guard 128 52) 49 9 256 33792 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 39 0x6a0000000d000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L11D256M1 : Mask (Guard 128 52) 49 11 256 33792 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 39 0x680000000d000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L7D128M2 : Mask (Guard 128 52) 49 7 128 21845 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 38 0x6cd5a346ad9a346cd5a346ad9a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L7D128M3 : Mask (Guard 128 52) 49 7 128 43690 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 38 0x6cd5a346ad9a346cd5a346ad9a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L5D64M2 : Mask (Guard 128 52) 49 5 64 4368 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 38 0x1b360001b3600000360000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L5D64M3 : Mask (Guard 128 52) 49 5 64 8704 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 38 0x1b360001b3600000360000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L9D128M1 : Mask (Guard 128 52) 49 9 128 52463 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 38 0x68d000068d000068d1a0068d1a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L11D128M1 : Mask (Guard 128 52) 49 11 128 52463 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 38 0x66cc00066cc00066cd98066cd9b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L7D64M1 : Mask (Guard 128 52) 49 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 38 0x6ad5a346ad5a346ad5a346ad5a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L9D64M1 : Mask (Guard 128 52) 49 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 38 0x66cd9b366cd9b366cd9b366cd9b3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L11D64M1 : Mask (Guard 128 52) 49 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 37 0x64c993264c993264c993264c9932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L7D32M1 : Mask (Guard 128 52) 49 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 37 0x6ad5a346ad5a346ad5a346ad5a34
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L9D32M1 : Mask (Guard 128 52) 49 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 37 0x64c993264c993264c993264c9932
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L11D32M1 : Mask (Guard 128 52) 49 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 37 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L13D32M1 : Mask (Guard 128 52) 49 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 37 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU49L15D32M1 : Mask (Guard 128 52) 49 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 36 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face49 : Face (Guard 128 52) 49 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU49L1D512M1
    (Mask.halves (l := 1) (d := 512) (m := 65519) (by decide)
    guardU49L1D1024M1
    guardU49L3D1024M1) (by decide +kernel))
    (Mask.merge (m := 65535) (Mask.merge (m := 65527)
    guardU49L3D512M2
    guardU49L3D512M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 512) (m := 8) (by decide)
    guardU49L5D1024M1
    guardU49L7D1024M1) (by decide +kernel)))
    (Mask.merge (m := 65535) (Mask.merge (m := 11159)
    guardU49L3D256M2
    guardU49L3D256M3 (by decide +kernel))
    (Mask.halves (l := 3) (d := 256) (m := 54376) (by decide)
    guardU49L5D512M1
    guardU49L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 64503)
    guardU49L5D256M2
    guardU49L5D256M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 1032) (by decide)
    guardU49L9D512M1
    guardU49L11D512M1) (by decide +kernel))
    guardU49L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 31743)
    guardU49L5D128M2
    guardU49L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 33792) (by decide)
    guardU49L9D256M1
    guardU49L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU49L7D128M2
    guardU49L7D128M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 13072)
    guardU49L5D64M2
    guardU49L5D64M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 64) (m := 52463) (by decide)
    guardU49L9D128M1
    guardU49L11D128M1) (by decide +kernel))
    guardU49L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU49L9D64M1
    guardU49L11D64M1)
    guardU49L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU49L9D32M1
    guardU49L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU49L13D32M1
    guardU49L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
