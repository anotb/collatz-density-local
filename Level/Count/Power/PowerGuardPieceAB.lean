module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 28, 29, 30, 31, 32 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L1D256M1 : Mask (Guard 128 52) 28 1 256 768 :=
  Bank.cover (T := guardL1D256) guardL1D256Ready 27 0x10a100000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L1D512M1 : Mask (Guard 128 52) 28 1 512 64767 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 28 0x3c78f1e3c780003c78f1e3c78f1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L3D512M1 : Mask (Guard 128 52) 28 3 512 64767 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 27 0x3c78f1e3c780003c78f1e3c78f1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L3D256M1 : Mask (Guard 128 52) 28 3 256 46971 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 26 0x420101f008501f008501f420101f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L5D512M1 : Mask (Guard 128 52) 28 5 512 18564 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 27 0x780003c000003c000000078000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L7D512M1 : Mask (Guard 128 52) 28 7 512 18564 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 26 0x780003c000003c000000078000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L3D128M1 : Mask (Guard 128 52) 28 3 128 4128 :=
  Bank.cover (T := guardL3D128) guardL3D128Ready 26 0x21000000000010800000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L5D256M1 : Mask (Guard 128 52) 28 5 256 61407 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 26 0x4080f804080f9f408001f4080f9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L7D256M1 : Mask (Guard 128 52) 28 7 256 61407 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 26 0x3c78f003c78f1e3c7801e3c78f1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L5D128M1 : Mask (Guard 128 52) 28 5 128 46899 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 25 0x4201020008502100010200001021
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L9D256M1 : Mask (Guard 128 52) 28 9 256 18636 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 26 0x780003c000003c780003c78000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L11D256M1 : Mask (Guard 128 52) 28 11 256 18636 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 25 0x780003c000003c780003c78000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L7D128M1 : Mask (Guard 128 52) 28 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 25 0x4080f9f4080f9f4080f9f4080f9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L5D64M1 : Mask (Guard 128 52) 28 5 64 12595 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 25 0x10210000021000102100010a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L9D128M1 : Mask (Guard 128 52) 28 9 128 52940 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 25 0x3c780003c78f003c780003c78000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L11D128M1 : Mask (Guard 128 52) 28 11 128 52940 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 25 0x3a740003a74e803a740003a74000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L7D64M1 : Mask (Guard 128 52) 28 7 64 65463 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 24 0x4284f9f4284f9f4200f9f0084f9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L13D128M1 : Mask (Guard 128 52) 28 13 128 72 :=
  Bank.cover (T := guardL13D128) guardL13D128Ready 25 0x740003a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L15D128M1 : Mask (Guard 128 52) 28 15 128 72 :=
  Bank.cover (T := guardL15D128) guardL15D128Ready 24 0x740003a00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L9D64M1 : Mask (Guard 128 52) 28 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 24 0x3c78f1e3c78f1e3c78f1e3c78f1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L11D64M1 : Mask (Guard 128 52) 28 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 24 0x3a74e9d3a74e9d3a74e9d3a74e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L7D32M1 : Mask (Guard 128 52) 28 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 24 0x4084f9f4280f9f4084f9f4280f9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L9D32M1 : Mask (Guard 128 52) 28 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 24 0x3a74e9d3a74e9d3a74e9d3a74e9d
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L11D32M1 : Mask (Guard 128 52) 28 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 23 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L13D32M1 : Mask (Guard 128 52) 28 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 23 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU28L15D32M1 : Mask (Guard 128 52) 28 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 23 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face28 : Face (Guard 128 52) 28 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU28L1D256M1
    (Mask.halves (l := 1) (d := 256) (m := 64767) (by decide)
    guardU28L1D512M1
    guardU28L3D512M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU28L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 18564) (by decide)
    guardU28L5D512M1
    guardU28L7D512M1) (by decide +kernel)))
    (Mask.merge (m := 65535) guardU28L3D128M1
    (Mask.halves (l := 3) (d := 128) (m := 61407) (by decide)
    guardU28L5D256M1
    guardU28L7D256M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU28L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 18636) (by decide)
    guardU28L9D256M1
    guardU28L11D256M1) (by decide +kernel))
    guardU28L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU28L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 52940) (by decide)
    guardU28L9D128M1
    guardU28L11D128M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU28L7D64M1
    (Mask.halves (l := 7) (d := 64) (m := 72) (by decide)
    guardU28L13D128M1
    guardU28L15D128M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU28L9D64M1
    guardU28L11D64M1)
    guardU28L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU28L9D32M1
    guardU28L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU28L13D32M1
    guardU28L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L1D256M1 : Mask (Guard 128 52) 29 1 256 13288 :=
  Bank.cover (T := guardL1D256) guardL1D256Ready 28 0x1122000112244891004400000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L1D512M1 : Mask (Guard 128 52) 29 1 512 52247 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 28 0x4080000408000000000200081020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L3D512M1 : Mask (Guard 128 52) 29 3 512 52247 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 28 0x3e7c0003e7c000000001f007cf9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L3D256M1 : Mask (Guard 128 52) 29 3 256 63487 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 27 0x4485020008902044850204489020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L5D512M1 : Mask (Guard 128 52) 29 5 512 2048 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 27 0x3e0000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L7D512M1 : Mask (Guard 128 52) 29 7 512 2048 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 27 0x3e0000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L5D256M1 : Mask (Guard 128 52) 29 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 27 0x4081020408102040810204081020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L7D256M1 : Mask (Guard 128 52) 29 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 26 0x4285020428502042850204285020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L5D128M1 : Mask (Guard 128 52) 29 5 128 65403 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 26 0x4489020448902000890204401020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L9D256M1 : Mask (Guard 128 52) 29 9 256 132 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 26 0x3e00000007c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L11D256M1 : Mask (Guard 128 52) 29 11 256 132 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 26 0x3e00000007c000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L7D128M1 : Mask (Guard 128 52) 29 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 26 0x4285020428502042850204285020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L5D64M1 : Mask (Guard 128 52) 29 5 64 4128 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 25 0x22000000000011000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L9D128M1 : Mask (Guard 128 52) 29 9 128 61407 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 26 0x3e7cf803e7cf9f3e7c01f3e7cf9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L11D128M1 : Mask (Guard 128 52) 29 11 128 61407 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 25 0x3e7cf803e7cf9f3e7c01f3e7cf9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L7D64M1 : Mask (Guard 128 52) 29 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 25 0x4285020428502042850204285020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L9D64M1 : Mask (Guard 128 52) 29 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 25 0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L11D64M1 : Mask (Guard 128 52) 29 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 25 0x3c78f1e3c78f1e3c78f1e3c78f1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L7D32M1 : Mask (Guard 128 52) 29 7 32 65463 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 24 0x4489020448902044010200089020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L13D64M1 : Mask (Guard 128 52) 29 13 64 72 :=
  Bank.cover (T := guardL13D64) guardL13D64Ready 25 0x780003c00000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L15D64M1 : Mask (Guard 128 52) 29 15 64 72 :=
  Bank.cover (T := guardL15D64) guardL15D64Ready 24 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L9D32M1 : Mask (Guard 128 52) 29 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 24 0x3c78f1e3c78f1e3c78f1e3c78f1e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L11D32M1 : Mask (Guard 128 52) 29 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 24 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L13D32M1 : Mask (Guard 128 52) 29 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 24 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU29L15D32M1 : Mask (Guard 128 52) 29 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 24 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face29 : Face (Guard 128 52) 29 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU29L1D256M1
    (Mask.halves (l := 1) (d := 256) (m := 52247) (by decide)
    guardU29L1D512M1
    guardU29L3D512M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU29L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 2048) (by decide)
    guardU29L5D512M1
    guardU29L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU29L5D256M1
    guardU29L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU29L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 132) (by decide)
    guardU29L9D256M1
    guardU29L11D256M1) (by decide +kernel))
    guardU29L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU29L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 61407) (by decide)
    guardU29L9D128M1
    guardU29L11D128M1) (by decide +kernel))
    guardU29L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU29L9D64M1
    guardU29L11D64M1)
    (Mask.merge (m := 65535) guardU29L7D32M1
    (Mask.halves (l := 7) (d := 32) (m := 72) (by decide)
    guardU29L13D64M1
    guardU29L15D64M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU29L9D32M1
    guardU29L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU29L13D32M1
    guardU29L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L1D512M1 : Mask (Guard 128 52) 30 1 512 65535 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 29 0x42850a142850a142850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L3D512M1 : Mask (Guard 128 52) 30 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 28 0x42850a142850a142850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L3D256M1 : Mask (Guard 128 52) 30 3 256 65535 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 28 0x44890a144890a144890a144890a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L3D128M1 : Mask (Guard 128 52) 30 3 128 512 :=
  Bank.cover (T := guardL3D128) guardL3D128Ready 27 0x118000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L5D256M1 : Mask (Guard 128 52) 30 5 256 65023 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 27 0x44890a1448802144890a144890a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L7D256M1 : Mask (Guard 128 52) 30 7 256 65023 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 27 0x42850a1428402142850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L5D128M1 : Mask (Guard 128 52) 30 5 128 65535 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 27 0x46890a1448d0a146890a1448d0a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L7D128M1 : Mask (Guard 128 52) 30 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 26 0x44890a144890a144890a144890a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L5D64M1 : Mask (Guard 128 52) 30 5 64 4659 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 26 0x22000118000011a200011a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L9D128M1 : Mask (Guard 128 52) 30 9 128 60876 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 26 0x4081000408002040800004080000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L11D128M1 : Mask (Guard 128 52) 30 11 128 60876 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 26 0x4081000408002040800004080000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L7D64M1 : Mask (Guard 128 52) 30 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 26 0x44890a144890a144890a144890a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L9D64M1 : Mask (Guard 128 52) 30 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 26 0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L11D64M1 : Mask (Guard 128 52) 30 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 25 0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L7D32M1 : Mask (Guard 128 52) 30 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 25 0x468d0a144890a1468d0a144890a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L9D32M1 : Mask (Guard 128 52) 30 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 25 0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L11D32M1 : Mask (Guard 128 52) 30 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 25 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L13D32M1 : Mask (Guard 128 52) 30 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 25 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU30L15D32M1 : Mask (Guard 128 52) 30 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 24 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face30 : Face (Guard 128 52) 30 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    guardU30L1D512M1
    guardU30L3D512M1)
    guardU30L3D256M1)
    (Mask.merge (m := 65535) guardU30L3D128M1
    (Mask.halves (l := 3) (d := 128) (m := 65023) (by decide)
    guardU30L5D256M1
    guardU30L7D256M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    guardU30L5D128M1
    guardU30L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU30L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 60876) (by decide)
    guardU30L9D128M1
    guardU30L11D128M1) (by decide +kernel))
    guardU30L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU30L9D64M1
    guardU30L11D64M1)
    guardU30L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU30L9D32M1
    guardU30L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU30L13D32M1
    guardU30L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L1D512M1 : Mask (Guard 128 52) 31 1 512 65535 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 30 0x42850a142850a142850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L3D512M1 : Mask (Guard 128 52) 31 3 512 65535 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 29 0x42850a142850a142850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L3D256M1 : Mask (Guard 128 52) 31 3 256 14335 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 28 0x11a200911a248911a248911a2
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L5D512M1 : Mask (Guard 128 52) 31 5 512 51200 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 29 0x4284000420000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L7D512M1 : Mask (Guard 128 52) 31 7 512 51200 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 28 0x4284000420000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L3D128M1 : Mask (Guard 128 52) 31 3 128 768 :=
  Bank.cover (T := guardL3D128) guardL3D128Ready 28 0x122400000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L5D256M1 : Mask (Guard 128 52) 31 5 256 64767 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 28 0x468d122468c000468d122468d122
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L7D256M1 : Mask (Guard 128 52) 31 7 256 64767 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 28 0x42850a1428400042850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L5D128M1 : Mask (Guard 128 52) 31 5 128 63483 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 27 0x4891123009112348911234801123
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L9D256M1 : Mask (Guard 128 52) 31 9 256 2052 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 27 0x440000000000000088000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L11D256M1 : Mask (Guard 128 52) 31 11 256 2052 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 27 0x420000000000000084000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L7D128M1 : Mask (Guard 128 52) 31 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 27 0x468d122468d122468d122468d122
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L5D64M1 : Mask (Guard 128 52) 31 5 64 14203 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 27 0x122300911a3009122348011a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L9D128M1 : Mask (Guard 128 52) 31 9 128 51332 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 27 0x4284000420000042000000084000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L11D128M1 : Mask (Guard 128 52) 31 11 128 51332 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 27 0x4080000400000040000000080000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L7D64M1 : Mask (Guard 128 52) 31 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 26 0x488d1224691122488d1224691122
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L9D64M1 : Mask (Guard 128 52) 31 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 26 0x42850a142850a142850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L11D64M1 : Mask (Guard 128 52) 31 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 26 0x4081020408102040810204081020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L7D32M1 : Mask (Guard 128 52) 31 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 26 0x468d122468d122468d122468d122
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L9D32M1 : Mask (Guard 128 52) 31 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 26 0x4081020408102040810204081020
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L11D32M1 : Mask (Guard 128 52) 31 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 25 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L13D32M1 : Mask (Guard 128 52) 31 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 25 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU31L15D32M1 : Mask (Guard 128 52) 31 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 25 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face31 : Face (Guard 128 52) 31 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    guardU31L1D512M1
    guardU31L3D512M1)
    (Mask.merge (m := 65535) guardU31L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 51200) (by decide)
    guardU31L5D512M1
    guardU31L7D512M1) (by decide +kernel)))
    (Mask.merge (m := 65535) guardU31L3D128M1
    (Mask.halves (l := 3) (d := 128) (m := 64767) (by decide)
    guardU31L5D256M1
    guardU31L7D256M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU31L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 2052) (by decide)
    guardU31L9D256M1
    guardU31L11D256M1) (by decide +kernel))
    guardU31L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU31L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 51332) (by decide)
    guardU31L9D128M1
    guardU31L11D128M1) (by decide +kernel))
    guardU31L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU31L9D64M1
    guardU31L11D64M1)
    guardU31L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU31L9D32M1
    guardU31L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU31L13D32M1
    guardU31L15D32M1)))

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L1D256M1 : Mask (Guard 128 52) 32 1 256 272 :=
  Bank.cover (T := guardL1D256) guardL1D256Ready 30 0x2500000250000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L1D512M1 : Mask (Guard 128 52) 32 1 512 65263 :=
  Bank.cover (T := guardL1D512) guardL1D512Ready 30 0x468d1a3468d180468d180468d1a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L3D512M1 : Mask (Guard 128 52) 32 3 512 65263 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 30 0x4489122448910044891004489122
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L3D256M1 : Mask (Guard 128 52) 32 3 256 32767 :=
  Bank.cover (T := guardL3D256) guardL3D256Ready 29 0x951a34a911a34a951a34a911a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L5D512M1 : Mask (Guard 128 52) 32 5 512 32768 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 29 0x4400000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L7D512M1 : Mask (Guard 128 52) 32 7 512 32768 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 29 0x4400000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L5D256M1 : Mask (Guard 128 52) 32 5 256 65535 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 29 0x468d1a3468d1a3468d1a3468d1a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L7D256M1 : Mask (Guard 128 52) 32 7 256 65535 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 28 0x46911a346911a346911a346911a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L5D128M1 : Mask (Guard 128 52) 32 5 128 47103 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 28 0x48011a300951a348951a34a951a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L9D256M1 : Mask (Guard 128 52) 32 9 256 18432 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 28 0x88000440000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L11D256M1 : Mask (Guard 128 52) 32 11 256 18432 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 28 0x88000440000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L7D128M1 : Mask (Guard 128 52) 32 7 128 65535 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 28 0x468d1a3468d1a3468d1a3468d1a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L5D64M1 : Mask (Guard 128 52) 32 5 64 4865 :=
  Bank.cover (T := guardL5D64) guardL5D64Ready 27 0x2500012a500000000000025
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L9D128M1 : Mask (Guard 128 52) 32 9 128 60670 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 27 0x4689180468800046891a24689180
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L11D128M1 : Mask (Guard 128 52) 32 11 128 60670 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 27 0x4489100448800044891224489100
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L7D64M1 : Mask (Guard 128 52) 32 7 64 65535 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 27 0x48911a348911a348911a348911a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L9D64M1 : Mask (Guard 128 52) 32 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 27 0x42850a142850a142850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L11D64M1 : Mask (Guard 128 52) 32 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 27 0x42850a142850a142850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L7D32M1 : Mask (Guard 128 52) 32 7 32 65535 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 26 0x4a911a348951a34a911a348951a3
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L9D32M1 : Mask (Guard 128 52) 32 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 26 0x42850a142850a142850a142850a1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L11D32M1 : Mask (Guard 128 52) 32 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 26 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L13D32M1 : Mask (Guard 128 52) 32 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 26 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU32L15D32M1 : Mask (Guard 128 52) 32 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 26 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face32 : Face (Guard 128 52) 32 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU32L1D256M1
    (Mask.halves (l := 1) (d := 256) (m := 65263) (by decide)
    guardU32L1D512M1
    guardU32L3D512M1) (by decide +kernel))
    (Mask.merge (m := 65535) guardU32L3D256M1
    (Mask.halves (l := 3) (d := 256) (m := 32768) (by decide)
    guardU32L5D512M1
    guardU32L7D512M1) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    guardU32L5D256M1
    guardU32L7D256M1))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU32L5D128M1
    (Mask.halves (l := 5) (d := 128) (m := 18432) (by decide)
    guardU32L9D256M1
    guardU32L11D256M1) (by decide +kernel))
    guardU32L7D128M1))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.merge (m := 65535) guardU32L5D64M1
    (Mask.halves (l := 5) (d := 64) (m := 60670) (by decide)
    guardU32L9D128M1
    guardU32L11D128M1) (by decide +kernel))
    guardU32L7D64M1))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU32L9D64M1
    guardU32L11D64M1)
    guardU32L7D32M1))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU32L9D32M1
    guardU32L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU32L13D32M1
    guardU32L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
