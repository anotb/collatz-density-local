module

public import Level.Count.Power.PowerGuardCover
public import Level.Count.Power.PowerGuardShelf

/-! # Guarded comparison at skips 60 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard

set_option maxRecDepth 10000

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L1D2048M4 : Mask (Guard 128 52) 60 1 2048 4369 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 49 0x830604083060c1830604083060c1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L1D2048M5 : Mask (Guard 128 52) 60 1 2048 17476 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 49 0x830604083060c1830604083060c1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L1D2048M6 : Mask (Guard 128 52) 60 1 2048 8738 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 49 0x830604083060c1830604083060c1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L1D2048M7 : Mask (Guard 128 52) 60 1 2048 34952 :=
  Bank.cover (T := guardL1D2048) guardL1D2048Ready 49 0x830604083060c1830604083060c1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L3D2048M2 : Mask (Guard 128 52) 60 3 2048 21845 :=
  Bank.cover (T := guardL3D2048) guardL3D2048Ready 48 0x8306040830204083060408302040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L3D2048M6 : Mask (Guard 128 52) 60 3 2048 8738 :=
  Bank.cover (T := guardL3D2048) guardL3D2048Ready 48 0x8306040830204083060408302040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L3D2048M7 : Mask (Guard 128 52) 60 3 2048 34952 :=
  Bank.cover (T := guardL3D2048) guardL3D2048Ready 48 0x8306040830204083060408302040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L3D1024M4 : Mask (Guard 128 52) 60 3 1024 4369 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 48 0x830604183060c0830604183060c0
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L3D1024M5 : Mask (Guard 128 52) 60 3 1024 17476 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 48 0x830604183060c0830604183060c0
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L3D1024M6 : Mask (Guard 128 52) 60 3 1024 8738 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 48 0x830604183060c0830604183060c0
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L3D1024M7 : Mask (Guard 128 52) 60 3 1024 34952 :=
  Bank.cover (T := guardL3D1024) guardL3D1024Ready 48 0x830604183060c0830604183060c0
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L3D512M1 : Mask (Guard 128 52) 60 3 512 8960 :=
  Bank.cover (T := guardL3D512) guardL3D512Ready 47 0x208000020c100000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D1024M4 : Mask (Guard 128 52) 60 5 1024 4113 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 47 0x8304041830400083060c183060c0
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D1024M5 : Mask (Guard 128 52) 60 5 1024 17476 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 47 0x8304041830400083060c183060c0
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D1024M6 : Mask (Guard 128 52) 60 5 1024 34 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 47 0x8304041830400083060c183060c0
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D1024M7 : Mask (Guard 128 52) 60 5 1024 34952 :=
  Bank.cover (T := guardL5D1024) guardL5D1024Ready 47 0x8304041830400083060c183060c0
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D1024M4 : Mask (Guard 128 52) 60 7 1024 4113 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 47 0x8304040830400083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D1024M5 : Mask (Guard 128 52) 60 7 1024 17476 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 47 0x8304040830400083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D1024M6 : Mask (Guard 128 52) 60 7 1024 34 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 47 0x8304040830400083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D1024M7 : Mask (Guard 128 52) 60 7 1024 34952 :=
  Bank.cover (T := guardL7D1024) guardL7D1024Ready 47 0x8304040830400083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D512M4 : Mask (Guard 128 52) 60 5 512 4369 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 47 0x1060c183060c183060c183060c1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D512M5 : Mask (Guard 128 52) 60 5 512 17476 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 47 0x1060c183060c183060c183060c1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D512M6 : Mask (Guard 128 52) 60 5 512 8738 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 47 0x1060c183060c183060c183060c1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D512M7 : Mask (Guard 128 52) 60 5 512 2184 :=
  Bank.cover (T := guardL5D512) guardL5D512Ready 47 0x1060c183060c183060c183060c1
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L9D1024M1 : Mask (Guard 128 52) 60 9 1024 32768 :=
  Bank.cover (T := guardL9D1024) guardL9D1024Ready 47 0x8000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L11D1024M1 : Mask (Guard 128 52) 60 11 1024 32768 :=
  Bank.cover (T := guardL11D1024) guardL11D1024Ready 47 0x8000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D512M4 : Mask (Guard 128 52) 60 7 512 4369 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 47 0x8306040830604083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D512M5 : Mask (Guard 128 52) 60 7 512 17476 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 47 0x8306040830604083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D512M6 : Mask (Guard 128 52) 60 7 512 8738 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 47 0x8306040830604083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D512M7 : Mask (Guard 128 52) 60 7 512 34952 :=
  Bank.cover (T := guardL7D512) guardL7D512Ready 47 0x8306040830604083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D256M2 : Mask (Guard 128 52) 60 5 256 4432 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 46 0x20c100020c101060c10000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D256M3 : Mask (Guard 128 52) 60 5 256 8736 :=
  Bank.cover (T := guardL5D256) guardL5D256Ready 46 0x20c100020c101060c10000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L9D512M2 : Mask (Guard 128 52) 60 9 512 17413 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 46 0x8304000830400082000008306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L9D512M3 : Mask (Guard 128 52) 60 9 512 34954 :=
  Bank.cover (T := guardL9D512) guardL9D512Ready 46 0x8304000830400082000008306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L11D512M2 : Mask (Guard 128 52) 60 11 512 17413 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 46 0x8304000810000082000008102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L11D512M3 : Mask (Guard 128 52) 60 11 512 34954 :=
  Bank.cover (T := guardL11D512) guardL11D512Ready 46 0x8304000810000082000008102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D256M2 : Mask (Guard 128 52) 60 7 256 5461 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 46 0x8202040830604083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D256M6 : Mask (Guard 128 52) 60 7 256 8738 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 46 0x8202040830604083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D256M7 : Mask (Guard 128 52) 60 7 256 34952 :=
  Bank.cover (T := guardL7D256) guardL7D256Ready 46 0x8202040830604083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L13D512M1 : Mask (Guard 128 52) 60 13 512 16384 :=
  Bank.cover (T := guardL13D512) guardL13D512Ready 46 0x100000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L15D512M1 : Mask (Guard 128 52) 60 15 512 16384 :=
  Bank.cover (T := guardL15D512) guardL15D512Ready 46 0x100000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D128M2 : Mask (Guard 128 52) 60 5 128 4352 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 46 0x20c100020c100020800000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L5D128M3 : Mask (Guard 128 52) 60 5 128 8736 :=
  Bank.cover (T := guardL5D128) guardL5D128Ready 46 0x20c100020c100020800000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L9D256M2 : Mask (Guard 128 52) 60 9 256 17493 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 46 0x8100000810000081000408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L9D256M3 : Mask (Guard 128 52) 60 9 256 34954 :=
  Bank.cover (T := guardL9D256) guardL9D256Ready 46 0x8100000810000081000408102040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L11D256M1 : Mask (Guard 128 52) 60 11 256 52447 :=
  Bank.cover (T := guardL11D256) guardL11D256Ready 46 0x81000008100000810003f8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D128M2 : Mask (Guard 128 52) 60 7 128 5461 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 45 0x2040010604083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D128M3 : Mask (Guard 128 52) 60 7 128 8874 :=
  Bank.cover (T := guardL7D128) guardL7D128Ready 45 0x2040010604083060408306040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L13D256M1 : Mask (Guard 128 52) 60 13 256 51200 :=
  Bank.cover (T := guardL13D256) guardL13D256Ready 45 0x8100000800000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L15D256M1 : Mask (Guard 128 52) 60 15 256 51200 :=
  Bank.cover (T := guardL15D256) guardL15D256Ready 45 0x8100000800000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L9D128M1 : Mask (Guard 128 52) 60 9 128 65535 :=
  Bank.cover (T := guardL9D128) guardL9D128Ready 45 0x8101fbf8101fbf8101fbf8101fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L11D128M1 : Mask (Guard 128 52) 60 11 128 65535 :=
  Bank.cover (T := guardL11D128) guardL11D128Ready 45 0x7efdfbf7efdfbf7efdfbf7efdfbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D64M2 : Mask (Guard 128 52) 60 7 64 21845 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 45 0x8106040830204081060408302040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D64M3 : Mask (Guard 128 52) 60 7 64 43690 :=
  Bank.cover (T := guardL7D64) guardL7D64Ready 45 0x8106040830204081060408302040
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L9D64M1 : Mask (Guard 128 52) 60 9 64 65535 :=
  Bank.cover (T := guardL9D64) guardL9D64Ready 44 0x7f01fbf7f01fbf7f01fbf7f01fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L11D64M1 : Mask (Guard 128 52) 60 11 64 65535 :=
  Bank.cover (T := guardL11D64) guardL11D64Ready 44 0x7cf9f3e7cf9f3e7cf9f3e7cf9f3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D32M2 : Mask (Guard 128 52) 60 7 32 21845 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 44 0x8101fbf8301fbf8101fbf8301fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L7D32M3 : Mask (Guard 128 52) 60 7 32 43690 :=
  Bank.cover (T := guardL7D32) guardL7D32Ready 44 0x8101fbf8301fbf8101fbf8301fbf
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L9D32M1 : Mask (Guard 128 52) 60 9 32 65535 :=
  Bank.cover (T := guardL9D32) guardL9D32Ready 44 0x7cf9f3e7cf9f3e7cf9f3e7cf9f3e
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L11D32M1 : Mask (Guard 128 52) 60 11 32 65535 :=
  Bank.cover (T := guardL11D32) guardL11D32Ready 44 0x142850a142850a142850a142850a
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L13D32M1 : Mask (Guard 128 52) 60 13 32 65535 :=
  Bank.cover (T := guardL13D32) guardL13D32Ready 44 0xc183060c183060c183060c18306
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- This packet selects a stopping length for each admitted lift.
private theorem guardU60L15D32M1 : Mask (Guard 128 52) 60 15 32 65535 :=
  Bank.cover (T := guardL15D32) guardL15D32Ready 43 0xa142850a142850a142850a14285
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
-- Join the disjoint residue masks and the complementary angular halves.
theorem face60 : Face (Guard 128 52) 60 1 1 1 4 :=
  Mask.all (Mask.halves (l := 1) (d := 4) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 64) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 128) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 256) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 512) (m := 65535) (by decide)
    (Mask.halves (l := 1) (d := 1024) (m := 65535) (by decide)
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU60L1D2048M4
    guardU60L1D2048M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU60L1D2048M6
    guardU60L1D2048M7 (by decide +kernel)) (by decide +kernel))
    (Mask.merge (m := 65535)
    guardU60L3D2048M2
    (Mask.merge (m := 43690)
    guardU60L3D2048M6
    guardU60L3D2048M7 (by decide +kernel)) (by decide +kernel)))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU60L3D1024M4
    guardU60L3D1024M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU60L3D1024M6
    guardU60L3D1024M7 (by decide +kernel)) (by decide +kernel)))
    (Mask.merge (m := 65535) guardU60L3D512M1
    (Mask.halves (l := 3) (d := 512) (m := 56575) (by decide)
    (Mask.merge (m := 56575)
    (Mask.merge (m := 21589)
    guardU60L5D1024M4
    guardU60L5D1024M5 (by decide +kernel))
    (Mask.merge (m := 34986)
    guardU60L5D1024M6
    guardU60L5D1024M7 (by decide +kernel)) (by decide +kernel))
    (Mask.merge (m := 56575)
    (Mask.merge (m := 21589)
    guardU60L7D1024M4
    guardU60L7D1024M5 (by decide +kernel))
    (Mask.merge (m := 34986)
    guardU60L7D1024M6
    guardU60L7D1024M7 (by decide +kernel)) (by decide +kernel))) (by decide +kernel)))
    (Mask.halves (l := 3) (d := 256) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 32767)
    (Mask.merge (m := 21845)
    guardU60L5D512M4
    guardU60L5D512M5 (by decide +kernel))
    (Mask.merge (m := 10922)
    guardU60L5D512M6
    guardU60L5D512M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 5) (d := 512) (m := 32768) (by decide)
    guardU60L9D1024M1
    guardU60L11D1024M1) (by decide +kernel))
    (Mask.merge (m := 65535)
    (Mask.merge (m := 21845)
    guardU60L7D512M4
    guardU60L7D512M5 (by decide +kernel))
    (Mask.merge (m := 43690)
    guardU60L7D512M6
    guardU60L7D512M7 (by decide +kernel)) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 128) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 13168)
    guardU60L5D256M2
    guardU60L5D256M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 256) (m := 52367) (by decide)
    (Mask.merge (m := 52367)
    guardU60L9D512M2
    guardU60L9D512M3 (by decide +kernel))
    (Mask.merge (m := 52367)
    guardU60L11D512M2
    guardU60L11D512M3 (by decide +kernel))) (by decide +kernel))
    (Mask.merge (m := 65535) (Mask.merge (m := 49151)
    guardU60L7D256M2
    (Mask.merge (m := 43690)
    guardU60L7D256M6
    guardU60L7D256M7 (by decide +kernel)) (by decide +kernel))
    (Mask.halves (l := 7) (d := 256) (m := 16384) (by decide)
    guardU60L13D512M1
    guardU60L15D512M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 64) (m := 65535) (by decide)
    (Mask.merge (m := 65535) (Mask.merge (m := 13088)
    guardU60L5D128M2
    guardU60L5D128M3 (by decide +kernel))
    (Mask.halves (l := 5) (d := 128) (m := 52447) (by decide)
    (Mask.merge (m := 52447)
    guardU60L9D256M2
    guardU60L9D256M3 (by decide +kernel))
    guardU60L11D256M1) (by decide +kernel))
    (Mask.merge (m := 65535) (Mask.merge (m := 14335)
    guardU60L7D128M2
    guardU60L7D128M3 (by decide +kernel))
    (Mask.halves (l := 7) (d := 128) (m := 51200) (by decide)
    guardU60L13D256M1
    guardU60L15D256M1) (by decide +kernel))))
    (Mask.halves (l := 3) (d := 32) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 64) (m := 65535) (by decide)
    guardU60L9D128M1
    guardU60L11D128M1)
    (Mask.merge (m := 65535)
    guardU60L7D64M2
    guardU60L7D64M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 16) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 32) (m := 65535) (by decide)
    guardU60L9D64M1
    guardU60L11D64M1)
    (Mask.merge (m := 65535)
    guardU60L7D32M2
    guardU60L7D32M3 (by decide +kernel))))
    (Mask.halves (l := 3) (d := 8) (m := 65535) (by decide)
    (Mask.halves (l := 5) (d := 16) (m := 65535) (by decide)
    guardU60L9D32M1
    guardU60L11D32M1)
    (Mask.halves (l := 7) (d := 16) (m := 65535) (by decide)
    guardU60L13D32M1
    guardU60L15D32M1)))

end CollatzLocal.Narrow.PowerGuard
end
