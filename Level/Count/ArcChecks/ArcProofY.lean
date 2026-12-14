module

public import Level.Count.ArcChecks.ArcProofBIG

/-! Certified interval tests. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem sweepPiece32 : Region 1 9 0x40048ed3ff00000 := by
  apply accepted_sound (j := 8) (xs := [
    (20, 0xdb7),
    (21, 0xdb7),
    (22, 0x73b7),
    (23, 0x73b7),
    (24, 0x73b7),
    (25, 0x33c979cf),
    (26, 0x3739cf),
    (27, 0x73b7),
    (28, 0xc7c59e72f),
    (29, 0x47c679cf),
    (32, 0x53c8f9cf),
    (34, 0xd2f1a79caf),
    (35, 0x4bca79cf),
    (37, 0x12f25e71f),
    (38, 0x4f179cf),
    (39, 0x73c6378cf25f),
    (43, 0x10557f187e47c9f),
    (46, 0x153ca3e53c9f),
    (58, 0x32c97c9646be4c7c993f)])
  decide +kernel

theorem sweepPiece144 : Region 8 9 0x48240e0004df800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x73b7),
    (12, 0xbcbb7),
    (13, 0x3c7b7),
    (14, 0x13c8de71f),
    (15, 0x3717977),
    (16, 0xdcbb7),
    (18, 0x11f0ee77),
    (19, 0xfcbb7),
    (22, 0x55c7b7),
    (37, 0xd2f0ae978f2f),
    (38, 0x4bca79cf),
    (39, 0xc2bbc68de2f1f),
    (46, 0x14155fc61f8f1f),
    (49, 0x54f28f972f),
    (55, 0x6b27c58aab578cf25f),
    (58, 0x4c5f0ad64f91f19f)])
  decide +kernel

theorem sweepPiece375 : Region 9 7 0x49249ffa0000101 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x155d977),
    (8, 0xab),
    (29, 0x4bc97b7),
    (31, 0xb3c97b7),
    (32, 0x5c67b7),
    (33, 0xc7c2d9e77),
    (34, 0x47c67b7),
    (35, 0x142df18f9cf),
    (36, 0x51f23e77),
    (37, 0x53c7b7),
    (38, 0x14f29ecf),
    (39, 0x13ca7b7),
    (40, 0x4bca7b7),
    (43, 0x13c7b7),
    (46, 0xc7c679cf),
    (49, 0x147c8f9cf),
    (52, 0x13ca79cf),
    (55, 0x13c9e77),
    (58, 0x13cbb7)])
  decide +kernel

theorem sweepPiece125 : Region 7 9 0x9201f434bff000 := by
  apply accepted_sound (j := 6) (xs := [
    (12, 0x3db7),
    (13, 0xf17b7),
    (14, 0x717b7),
    (15, 0x173b7),
    (16, 0xdcbb7),
    (17, 0x71bb7),
    (18, 0x3cbb7),
    (19, 0x3f27b7),
    (20, 0xf0fb7),
    (21, 0x1c7b7),
    (23, 0x172bb7),
    (26, 0x3c97b7),
    (28, 0xcf25e77),
    (29, 0xdc67b7),
    (34, 0x14f23e77),
    (36, 0x53ca79cf),
    (37, 0x4bca7b7),
    (38, 0x46f1a5e3cf),
    (39, 0x4bc979cf),
    (40, 0xcbc979cf),
    (49, 0x54bca8f972f),
    (52, 0x4af2978f1f),
    (55, 0xcf197972f)])
  decide +kernel

theorem sweepPiece358 : Region 8 7 0x49249f500000101 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x155d977),
    (8, 0xab),
    (32, 0x2cf167b7),
    (34, 0x10b7c58f9cf),
    (36, 0x517ca15be71f),
    (37, 0x53c8fb7),
    (38, 0x5d2f28f972f),
    (39, 0x14bca79cf),
    (40, 0x11bc6979cf),
    (43, 0xcf25e77),
    (46, 0xc7c178f8f2f),
    (49, 0x147c87e71f),
    (52, 0x14bca79cf),
    (55, 0x4bc979cf),
    (58, 0x33c679cf)])
  decide +kernel

theorem sweepPiece110 : Region 10 10 0x2495fdb400000 := by
  apply accepted_sound (j := 6) (xs := [
    (22, 0x173b7),
    (24, 0x4bcae77),
    (25, 0xbcbb7),
    (27, 0xcf25e77),
    (28, 0xdc7b7),
    (30, 0x47c679cf),
    (31, 0x47c9e77),
    (32, 0x142df18f8f1f),
    (33, 0x51f22f9cf),
    (34, 0x14f23e77),
    (35, 0x174f28f972f),
    (36, 0x53ca79cf),
    (38, 0x12f2979cf),
    (40, 0x33c979cf),
    (43, 0xaaf1f05e3e4f19f),
    (46, 0x143f21f93c3f),
    (49, 0x152f2a3e4f2f)])
  decide +kernel

theorem sweepPiece111 : Region 11 10 0x2495fdb400000 := by
  apply accepted_sound (j := 6) (xs := [
    (22, 0x5c7b7),
    (24, 0x4bcae77),
    (25, 0xbcbb7),
    (27, 0xcf25e77),
    (28, 0xdc7b7),
    (30, 0x47c679cf),
    (31, 0x11f2e77),
    (32, 0x142df18f8f1f),
    (33, 0x147c8f9cf),
    (34, 0x14f27b7),
    (35, 0xd3ca3e5cf),
    (36, 0x53ca79cf),
    (38, 0x12f2979cf),
    (40, 0x33c979cf),
    (43, 0x2abc7c178f93c6f),
    (46, 0x143f21f93c3f),
    (49, 0x152f29e4f2f)])
  decide +kernel

theorem sweepPiece156 : Region 18 10 0x100902bfa24000 := by
  apply accepted_sound (j := 5) (xs := [
    (14, 0xf17b7),
    (17, 0x5c6ecf),
    (21, 0x4f0fb7),
    (23, 0x15ca7b7),
    (24, 0x172bb7),
    (25, 0x4bca9e77),
    (26, 0xbc97b7),
    (27, 0xf17b7),
    (28, 0x33c95e77),
    (29, 0xcf19ecf),
    (31, 0x11f0b679cf),
    (33, 0x50b7c62f8f1f),
    (40, 0x31bc8de71f),
    (43, 0x33c679cf),
    (52, 0x14af2a5e4bc9f)])
  decide +kernel

theorem sweepPiece261 : Region 11 8 0x1248fed0800000 := by
  apply accepted_sound (j := 4) (xs := [
    (23, 0x570fb7),
    (28, 0xbc97b7),
    (30, 0x5b3c97b7),
    (31, 0xdc67b7),
    (33, 0x47c67b7),
    (34, 0x142b7c63e3cf),
    (35, 0x51f22f9cf),
    (36, 0x53c8fb7),
    (37, 0x74f28f9cf),
    (38, 0x53ca7b7),
    (39, 0x3cbb7),
    (43, 0x73c6379cf),
    (46, 0x47c679cf),
    (49, 0x53c8f9cf),
    (52, 0x13ca79cf)])
  decide +kernel

theorem sweepPiece157 : Region 19 10 0x100902bfa24000 := by
  apply accepted_sound (j := 5) (xs := [
    (14, 0xf17b7),
    (17, 0xdc6ecf),
    (21, 0xf0fb7),
    (23, 0x15ca7b7),
    (24, 0x172bb7),
    (25, 0x4bca9e77),
    (26, 0xbc97b7),
    (27, 0xf17b7),
    (28, 0x33c95e77),
    (29, 0xcf27b7),
    (31, 0x47c3679cf),
    (33, 0x50b7c62f8f1f),
    (40, 0x31bc8de71f),
    (43, 0x33c679cf),
    (52, 0x4af2a5e4bc9f)])
  decide +kernel

theorem sweepPiece165 : Region 10 9 0x48fd485db800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x1cbb7),
    (12, 0xbcbb7),
    (13, 0xbc7b7),
    (15, 0x33c5e77),
    (16, 0x1dc7b7),
    (18, 0x13c3bb7),
    (19, 0xfcbb7),
    (20, 0x10bf23ecf),
    (22, 0x15c7b7),
    (27, 0x4bc97b7),
    (30, 0x33c67b7),
    (32, 0x10b7c58f9cf),
    (34, 0x145f2855be71f),
    (35, 0x53c8f9cf),
    (36, 0x55d2f1a2f972f),
    (37, 0x52f1a79cf),
    (38, 0x12f29e77),
    (39, 0x10bbca5e3cf),
    (43, 0x2abc7c39e72f),
    (46, 0x47c8f9cf)])
  decide +kernel

theorem sweepPiece97 : Region 8 10 0x495fff000000 := by
  apply accepted_sound (j := 6) (xs := [
    (24, 0x4bcae77),
    (25, 0x3c9ecf),
    (26, 0x3c7b7),
    (27, 0x33c979cf),
    (28, 0xcf19ecf),
    (29, 0x171bb7),
    (30, 0x11f1679cf),
    (31, 0x47c8f9cf),
    (32, 0x142df22f8f1f),
    (33, 0x51f216f971f),
    (34, 0x53c8f9cf),
    (35, 0x5d2f28f972f),
    (36, 0x14bca79cf),
    (38, 0x46f2978f1f),
    (40, 0xcf25e5cf),
    (43, 0x2aabc3f0578f91f19f),
    (46, 0x14155fc982fe4f23f)])
  decide +kernel

theorem sweepPiece152 : Region 9 9 0x40fd405db800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x73b7),
    (12, 0xbcbb7),
    (13, 0xbc7b7),
    (15, 0x3717977),
    (16, 0x7727b7),
    (18, 0x11f0ee77),
    (19, 0xfcbb7),
    (20, 0x10bf21fb1f),
    (22, 0x15c7b7),
    (30, 0xb3c2d9ecf),
    (32, 0x50aadf163e3cf),
    (34, 0x145f28556f971f),
    (35, 0xd3ca2f9cf),
    (36, 0x155d2f1a4be572f),
    (37, 0x34bc2e9e72f),
    (38, 0x4bca79cf),
    (39, 0x30bbc6978f1f),
    (46, 0x10fc63e71f)])
  decide +kernel

theorem sweepPiece185 : Region 12 9 0x48ff694b9800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x1cbb7),
    (12, 0xbcbb7),
    (15, 0x13c2de77),
    (16, 0x1dc7b7),
    (17, 0x73c67b2f),
    (19, 0x7cbb7),
    (22, 0x5c7b7),
    (24, 0x172bb7),
    (27, 0xbc97b7),
    (29, 0x5b3c97b7),
    (30, 0xdc67b7),
    (32, 0x11f19e77),
    (33, 0x50aadf18f8f1f),
    (34, 0x145f216f9cf),
    (35, 0x53c8fb7),
    (36, 0x174bca3e5cf),
    (37, 0x53ca79cf),
    (38, 0x13cbb7),
    (39, 0x12f2979cf),
    (43, 0x33c679cf),
    (46, 0x47c8f9cf)])
  decide +kernel

theorem sweepPiece100 : Region 9 10 0x495fff000000 := by
  apply accepted_sound (j := 6) (xs := [
    (24, 0x4bcae77),
    (25, 0x2f27b7),
    (26, 0x3c7b7),
    (27, 0xcf25e77),
    (28, 0xcf27b7),
    (29, 0x171bb7),
    (30, 0x47c679cf),
    (31, 0x11f279cf),
    (32, 0x50b7c62f8f1f),
    (33, 0x51f22f9cf),
    (34, 0x53c8f9cf),
    (35, 0x5d2f28f972f),
    (36, 0x14bca79cf),
    (38, 0x46f2978f1f),
    (40, 0x33c979cf),
    (43, 0x2abc3f0578f91f19f),
    (46, 0x50fc82fe4f23f)])
  decide +kernel

theorem sweepPiece394 : Region 10 7 0x249fffd000101 := by
  apply accepted_sound (j := 3) (xs := [
    (0, 0x155d977),
    (8, 0xab),
    (24, 0x570fb7),
    (26, 0x172bb7),
    (27, 0x12f1a9e77),
    (28, 0x12f27b7),
    (29, 0x3c7b7),
    (30, 0x33c97b7),
    (31, 0x3727b7),
    (32, 0x5cbb7),
    (33, 0x47c67b7),
    (34, 0x7cbb7),
    (35, 0x11f23ecf),
    (36, 0x13c8fb7),
    (37, 0x73b7),
    (38, 0x53ca7b7),
    (39, 0x1cbb7),
    (40, 0x3cbb7),
    (43, 0x73b7),
    (46, 0x11f19e77),
    (49, 0x13c8fb7)])
  decide +kernel

theorem sweepPiece409 : Region 11 7 0x249ffffe00300 := by
  apply accepted_sound (j := 3) (xs := [
    (8, 0xab),
    (9, 0x33b7),
    (21, 0x7cbb7),
    (22, 0x10bf23ecf),
    (23, 0xf0fb7),
    (24, 0x173b7),
    (25, 0x5727b7),
    (26, 0x5cbb7),
    (27, 0x12f2bb7),
    (28, 0x3cbb7),
    (29, 0x73b7),
    (30, 0x13c7b7),
    (31, 0x173b7),
    (32, 0x73b7),
    (33, 0x13cbb7),
    (34, 0x73b7),
    (35, 0x1f27b7),
    (36, 0x3c7b7),
    (37, 0x73b7),
    (38, 0x1727b7),
    (39, 0x73b7),
    (40, 0x73b7),
    (43, 0x73b7),
    (46, 0x13cbb7),
    (49, 0x1c7b7)])
  decide +kernel

theorem sweepPiece189 : Region 13 9 0x9ffed6b1800 := by
  apply accepted_sound (j := 5) (xs := [
    (11, 0x72bb7),
    (12, 0xf2bb7),
    (16, 0x1dc7b7),
    (17, 0x5cf19ecf),
    (19, 0x7cbb7),
    (21, 0x3c1fb7),
    (22, 0x5c7b7),
    (24, 0x172bb7),
    (26, 0x12bca7b7),
    (27, 0xf17b7),
    (29, 0x33c97b7),
    (30, 0x1727b7),
    (31, 0x31f0b679cf),
    (32, 0x47c67b7),
    (33, 0x142b7c63e3cf),
    (34, 0x51f22f9cf),
    (35, 0x14f0fb7),
    (36, 0x174f28f9cf),
    (37, 0x14f29ecf),
    (38, 0x3cbb7),
    (39, 0x12f2979cf),
    (40, 0x11bc979cf),
    (43, 0x33c679cf)])
  decide +kernel

theorem sweepPiece232 : Region 18 9 0x90ffff90c00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0xab),
    (11, 0x1c6bb7),
    (16, 0x1cf237977),
    (19, 0x47c39e77),
    (20, 0xfcbb7),
    (21, 0x10fc8fb1f),
    (22, 0x13c1fb7),
    (23, 0x15c7b7),
    (24, 0x54f29ecf),
    (25, 0x4f2bb7),
    (26, 0x12f2a78f7),
    (27, 0x12bc97b7),
    (28, 0xf17b7),
    (29, 0x33c95e77),
    (30, 0xcf27b7),
    (31, 0x5c67b7),
    (32, 0x47c59e77),
    (33, 0x47c67b7),
    (34, 0x50b7c63e71f),
    (35, 0x51f22f9cf),
    (40, 0x30bbc6978f1f),
    (43, 0x73c65e5cf)])
  decide +kernel

theorem sweepPiece235 : Region 19 9 0x90ffffd0c00 := by
  apply accepted_sound (j := 4) (xs := [
    (10, 0xab),
    (11, 0x1cbb7),
    (16, 0x73c8b7977),
    (18, 0x1cf0e7b2f),
    (19, 0x11f0ee77),
    (20, 0x7cbb7),
    (21, 0x10fc8fb1f),
    (22, 0x4f0fb7),
    (23, 0x15c7b7),
    (24, 0x153ca7b7),
    (25, 0x172bb7),
    (26, 0x4bca9e77),
    (27, 0x4bc97b7),
    (28, 0xf17b7),
    (29, 0x33c95e77),
    (30, 0xcf27b7),
    (31, 0x171bb7),
    (32, 0x11f19e77),
    (33, 0x11f27b7),
    (34, 0x437c8f9cf),
    (35, 0x51f23e77),
    (40, 0x30bbca5e3cf),
    (43, 0xcf1979cf)])
  decide +kernel

theorem sweepPiece246 : Region 10 8 0x1240fa80000000 := by
  apply accepted_sound (j := 4) (xs := [
    (31, 0x33c67b7),
    (33, 0x42df1679cf),
    (35, 0x517ca15be71f),
    (36, 0x14f23e77),
    (37, 0x15d2f28f972f),
    (38, 0x14bca79cf),
    (39, 0x12f27b7),
    (46, 0x43f0e3e3cf),
    (49, 0x53c8f9cf),
    (52, 0x4bca79cf)])
  decide +kernel

theorem sweepPiece148 : Region 16 10 0x91fffb20000 := by
  apply accepted_sound (j := 5) (xs := [
    (17, 0x171bb2f),
    (20, 0x1f23ecf),
    (21, 0x4f0fb7),
    (23, 0x5729ecf),
    (24, 0x4f2bb7),
    (25, 0x4bca9e3cf),
    (26, 0x12f25ecf),
    (27, 0xf17b7),
    (28, 0xcf2579cf),
    (29, 0xcf19ecf),
    (30, 0x5c67b7),
    (31, 0x11f0b679cf),
    (32, 0x11f18f9cf),
    (33, 0x50b7c986f8f1f),
    (34, 0x147ca16f971f),
    (35, 0x53c8f9cf),
    (36, 0x174bc68f972f),
    (40, 0xc6f2177971f),
    (43, 0x1c7c39e72f)])
  decide +kernel

theorem sweepPiece305 : Region 13 8 0x497fffd00200 := by
  apply accepted_sound (j := 4) (xs := [
    (9, 0xab),
    (20, 0x3f1bb7),
    (22, 0x7c1fb7),
    (23, 0x5c7b7),
    (24, 0xd4f27b7),
    (25, 0x172bb7),
    (26, 0x4bca9e77),
    (27, 0xbcbb7),
    (28, 0x3c7b7),
    (29, 0x33c97b7),
    (30, 0xdc7b7),
    (31, 0x173b7),
    (32, 0x13c67b7),
    (33, 0x7cbb7),
    (34, 0x47c63ecf),
    (35, 0x13c8fb7),
    (36, 0x1c7b7),
    (37, 0x53ca7b7),
    (38, 0x5cbb7),
    (40, 0x12f2979cf),
    (43, 0x33c979cf),
    (46, 0x11f27b7)])
  decide +kernel

theorem sweepPiece199 : Region 15 9 0x9bfffe95000 := by
  apply accepted_sound (j := 5) (xs := [
    (12, 0xf16bb7),
    (14, 0x116f237b1f),
    (16, 0x1dc7b7),
    (19, 0x3cbb7),
    (21, 0xf0fb7),
    (22, 0x5c7b7),
    (23, 0x55c7b7),
    (24, 0x5cbb7),
    (25, 0x12f2a7b7),
    (26, 0xbcbb7),
    (27, 0x3c7b7),
    (28, 0x4f257b7),
    (29, 0x33c7b7),
    (30, 0x173b7),
    (31, 0x33c67b7),
    (32, 0x47cbb7),
    (33, 0x42df18f9cf),
    (34, 0x11f23ecf),
    (35, 0x5c7b7),
    (36, 0x14f28f9cf),
    (37, 0x5ca7b7),
    (39, 0x4bca7b7),
    (40, 0x4bc979cf),
    (43, 0x33c67b7)])
  decide +kernel

theorem sweepPiece150 : Region 17 10 0x91fffb20000 := by
  apply accepted_sound (j := 5) (xs := [
    (17, 0x5c6ecf),
    (20, 0x1f23ecf),
    (21, 0x4f0fb7),
    (23, 0x15ca7b7),
    (24, 0x172bb7),
    (25, 0x12f2a79cf),
    (26, 0x2f25ecf),
    (27, 0xf17b7),
    (28, 0xcf2579cf),
    (29, 0xcf19ecf),
    (30, 0x5c67b7),
    (31, 0x11f0b679cf),
    (32, 0x11f18f9cf),
    (33, 0x142df262f8f1f),
    (34, 0x147c85be71f),
    (35, 0x53c8f9cf),
    (36, 0x5d2f28f972f),
    (40, 0x31bc8de71f),
    (43, 0x31f19e72f)])
  decide +kernel

theorem sweepPiece123 : Region 12 10 0x495fdb400000 := by
  apply accepted_sound (j := 6) (xs := [
    (22, 0x5c7b7),
    (24, 0x12f2bb7),
    (25, 0xbcbb7),
    (27, 0xcf25e77),
    (28, 0xdc7b7),
    (30, 0x47c679cf),
    (31, 0x47cbb7),
    (32, 0x42df18f9cf),
    (33, 0x147c8f9cf),
    (34, 0x53c7b7),
    (35, 0x34f28f9cf),
    (36, 0x53ca79cf),
    (38, 0x12f2979cf),
    (40, 0x33c979cf),
    (43, 0x71f05e793c6f),
    (46, 0x143f21f8f1f)])
  decide +kernel

theorem sweepPiece124 : Region 13 10 0x495fdb400000 := by
  apply accepted_sound (j := 6) (xs := [
    (22, 0x5c7b7),
    (24, 0x4f2bb7),
    (25, 0x3cbb7),
    (27, 0x4f17b7),
    (28, 0xdc7b7),
    (30, 0x13c679cf),
    (31, 0x47cbb7),
    (32, 0x42df18f9cf),
    (33, 0x47c8f9cf),
    (34, 0x15c7b7),
    (35, 0x14f28f9cf),
    (36, 0x14f29ecf),
    (38, 0x4bca79cf),
    (40, 0x4f25e77),
    (43, 0x1c7c39e3c6f),
    (46, 0x50fc87e71f)])
  decide +kernel

theorem sweepPiece0 : Region 0 3 0x2 := by
  apply accepted_sound (j := 3) (xs := [
    (1, 0x1)])
  decide +kernel

end CollatzLocal.Narrow.Trace
end
